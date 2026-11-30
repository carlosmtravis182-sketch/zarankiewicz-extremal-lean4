#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

static constexpr int MAXM = 20;
static constexpr int MAXN = 32;

struct OrbitVar {
    std::vector<std::pair<int, int>> cells;
    int weight = 0;
};

struct BitMat {
    int m = 0, n = 0;
    uint32_t row[MAXM]{};
    uint32_t col[MAXN]{};
    int ones = 0;
    int64_t viol = 0;

    void clear(int mm, int nn) {
        m = mm; n = nn;
        std::memset(row, 0, sizeof(row));
        std::memset(col, 0, sizeof(col));
        ones = 0; viol = 0;
    }

    inline bool get(int r, int c) const { return (row[r] >> c) & 1u; }

    inline int64_t delta_add(int r, int c) const {
        uint32_t mask = col[c] & ~(1u << r);
        int64_t d = 0;
        uint32_t rr = row[r];
        while (mask) {
            int r1 = __builtin_ctz(mask); mask &= mask - 1;
            uint32_t m1 = rr & row[r1];
            if (__builtin_popcount(m1) < 2) continue;
            uint32_t mask2 = mask;
            while (mask2) {
                int r2 = __builtin_ctz(mask2); mask2 &= mask2 - 1;
                int k = __builtin_popcount(m1 & row[r2]);
                if (k >= 2) d += (k * (k - 1)) >> 1;
            }
        }
        return d;
    }

    inline int64_t delta_remove(int r, int c) const {
        uint32_t mask = col[c] & ~(1u << r);
        int64_t d = 0;
        uint32_t rr = row[r];
        while (mask) {
            int r1 = __builtin_ctz(mask); mask &= mask - 1;
            uint32_t m1 = rr & row[r1];
            if (__builtin_popcount(m1) < 3) continue;
            uint32_t mask2 = mask;
            while (mask2) {
                int r2 = __builtin_ctz(mask2); mask2 &= mask2 - 1;
                int k = __builtin_popcount(m1 & row[r2]);
                if (k >= 3) d -= ((k - 1) * (k - 2)) >> 1;
            }
        }
        return d;
    }

    inline void set_one(int r, int c) {
        viol += delta_add(r, c);
        row[r] |= (1u << c); col[c] |= (1u << r); ones++;
    }

    inline void set_zero(int r, int c) {
        viol += delta_remove(r, c);
        row[r] &= ~(1u << c); col[c] &= ~(1u << r); ones--;
    }

    int64_t recompute_viol() const {
        int64_t v = 0;
        for (int r1 = 0; r1 < m; ++r1) {
            uint32_t a = row[r1];
            for (int r2 = r1 + 1; r2 < m; ++r2) {
                uint32_t ab = a & row[r2];
                if (__builtin_popcount(ab) < 3) continue;
                for (int r3 = r2 + 1; r3 < m; ++r3) {
                    int k = __builtin_popcount(ab & row[r3]);
                    if (k >= 3) v += (int64_t)k * (k - 1) * (k - 2) / 6;
                }
            }
        }
        return v;
    }

    std::string to_string() const {
        std::string s; s.reserve(m * (n + 1));
        for (int r = 0; r < m; ++r) {
            for (int c = 0; c < n; ++c) s.push_back(get(r, c) ? '1' : '0');
            s.push_back('\n');
        }
        return s;
    }
};

static inline uint64_t splitmix64(uint64_t& x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

struct FastRNG {
    uint64_t s;
    explicit FastRNG(uint64_t seed) : s(seed ? seed : 0xdeadbeef12345678ULL) {}
    inline uint64_t next() { return splitmix64(s); }
    inline int randint(int hi) { return (int)(next() % (uint64_t)hi); }
    inline double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct GroupAction {
    std::string name;
    std::vector<std::vector<int>> rperm;
    std::vector<std::vector<int>> cperm;
};

// Partition m x n cells into exact orbits under a group action (represented by all group elements)
std::vector<OrbitVar> orbits_from_action(int m, int n, const GroupAction& G) {
    std::vector<uint8_t> vis(m * n, 0);
    std::vector<OrbitVar> vars;
    int order = (int)G.rperm.size();
    for (int r = 0; r < m; ++r) {
        for (int c = 0; c < n; ++c) {
            if (vis[r * n + c]) continue;
            OrbitVar v;
            for (int g = 0; g < order; ++g) {
                int nr = G.rperm[g][r];
                int nc = G.cperm[g][c];
                if (!vis[nr * n + nc]) {
                    vis[nr * n + nc] = 1;
                    v.cells.push_back({nr, nc});
                }
            }
            v.weight = (int)v.cells.size();
            vars.push_back(std::move(v));
        }
    }
    return vars;
}

// Helper: greedy decomposition of N into divisors of k (e.g. for Z_k mixed orbit lengths!)
std::vector<int> greedy_div_blocks(int N, int k, bool prefer_half = false) {
    std::vector<int> divs;
    for (int d = k; d >= 1; --d) if (k % d == 0) divs.push_back(d);
    std::vector<int> blocks;
    int rem = N;
    if (prefer_half && k % 2 == 0 && rem >= k / 2) {
        // Reserve one k/2 block if helpful
        int full = (rem - k / 2) / k;
        for (int i = 0; i < full; ++i) { blocks.push_back(k); rem -= k; }
        if (rem >= k / 2) { blocks.push_back(k / 2); rem -= k / 2; }
    }
    for (int d : divs) {
        while (rem >= d) { blocks.push_back(d); rem -= d; }
    }
    return blocks;
}

// Build cyclic Z_k action with arbitrary divisor block sizes on rows & cols
GroupAction make_cyclic_mixed(int m, int n, int k, const std::vector<int>& rblocks,
                              const std::vector<int>& cblocks, const std::string& tag) {
    GroupAction G;
    G.name = tag;
    G.rperm.assign(k, std::vector<int>(m));
    G.cperm.assign(k, std::vector<int>(n));
    for (int g = 0; g < k; ++g) {
        int off = 0;
        for (int b : rblocks) {
            for (int i = 0; i < b; ++i) G.rperm[g][off + i] = off + ((i + g) % b);
            off += b;
        }
        off = 0;
        for (int b : cblocks) {
            for (int i = 0; i < b; ++i) G.cperm[g][off + i] = off + ((i + g) % b);
            off += b;
        }
    }
    return G;
}

// Build Abelian product Z_a x Z_b action (order a*b) with blocks of size a*b, a, b, 1
GroupAction make_product_group(int m, int n, int a, int b) {
    GroupAction G;
    int ab = a * b;
    G.name = "Z" + std::to_string(a) + "xZ" + std::to_string(b);
    G.rperm.assign(ab, std::vector<int>(m));
    G.cperm.assign(ab, std::vector<int>(n));

    auto fill_dim = [&](int N, std::vector<std::vector<int>>& perm) {
        int off = 0;
        while (N - off >= ab) {
            for (int ga = 0; ga < a; ++ga)
                for (int gb = 0; gb < b; ++gb) {
                    int g = ga * b + gb;
                    for (int ia = 0; ia < a; ++ia)
                        for (int ib = 0; ib < b; ++ib)
                            perm[g][off + ia * b + ib] = off + ((ia + ga) % a) * b + ((ib + gb) % b);
                }
            off += ab;
        }
        while (N - off >= b) {
            for (int ga = 0; ga < a; ++ga)
                for (int gb = 0; gb < b; ++gb) {
                    int g = ga * b + gb;
                    for (int ib = 0; ib < b; ++ib) perm[g][off + ib] = off + ((ib + gb) % b);
                }
            off += b;
        }
        while (N - off >= a) {
            for (int ga = 0; ga < a; ++ga)
                for (int gb = 0; gb < b; ++gb) {
                    int g = ga * b + gb;
                    for (int ia = 0; ia < a; ++ia) perm[g][off + ia] = off + ((ia + ga) % a);
                }
            off += a;
        }
        while (off < N) {
            for (int g = 0; g < ab; ++g) perm[g][off] = off;
            off++;
        }
    };
    fill_dim(m, G.rperm);
    fill_dim(n, G.cperm);
    return G;
}

// Build Dihedral group D_k (order 2k) on blocks of size k (+ fixed remainder)
GroupAction make_dihedral(int m, int n, int k) {
    GroupAction G;
    G.name = "D" + std::to_string(k);
    G.rperm.assign(2 * k, std::vector<int>(m));
    G.cperm.assign(2 * k, std::vector<int>(n));
    auto fill_dim = [&](int N, std::vector<std::vector<int>>& perm) {
        int off = 0;
        while (N - off >= k) {
            for (int s = 0; s < 2; ++s)
                for (int r = 0; r < k; ++r) {
                    int g = s * k + r;
                    for (int i = 0; i < k; ++i) {
                        int ni = s ? ((k - i + r) % k) : ((i + r) % k);
                        perm[g][off + i] = off + ni;
                    }
                }
            off += k;
        }
        while (off < N) {
            for (int g = 0; g < 2 * k; ++g) perm[g][off] = off;
            off++;
        }
    };
    fill_dim(m, G.rperm);
    fill_dim(n, G.cperm);
    return G;
}

inline void toggle_orbit(BitMat& M, const OrbitVar& v, uint8_t& state) {
    if (state) {
        for (auto [r, c] : v.cells) M.set_zero(r, c);
        state = 0;
    } else {
        for (auto [r, c] : v.cells) M.set_one(r, c);
        state = 1;
    }
}

std::mutex g_mtx;
int g_best_ones = -1;
BitMat g_best_mat;
std::string g_best_desc;

void run_group_sa(int tid, int m, int n, const std::vector<OrbitVar>& vars,
                  const std::string& gname, double seconds) {
    int nvars = (int)vars.size();
    if (nvars == 0 || nvars > 140) return;

    FastRNG rng(0xabcdef0123456789ULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    static constexpr int R = 6;
    double temps[R];
    for (int r = 0; r < R; ++r) temps[r] = 0.25 * std::pow(14.0 / 0.25, (double)r / (R - 1));
    double pens[R] = {7.5, 6.0, 4.5, 3.2, 2.4, 1.8};

    BitMat reps[R];
    std::vector<uint8_t> st[R];
    for (int r = 0; r < R; ++r) {
        reps[r].clear(m, n);
        st[r].assign(nvars, 0);
        std::vector<int> perm(nvars);
        std::iota(perm.begin(), perm.end(), 0);
        for (int i = nvars - 1; i > 0; --i) std::swap(perm[i], perm[rng.randint(i + 1)]);
        for (int idx : perm) {
            toggle_orbit(reps[r], vars[idx], st[r][idx]);
            if (reps[r].viol > 0) toggle_orbit(reps[r], vars[idx], st[r][idx]);
        }
    }

    auto check_best = [&](const BitMat& M) {
        if (M.viol == 0 && M.ones > g_best_ones) {
            std::lock_guard<std::mutex> lk(g_mtx);
            if (M.ones > g_best_ones && M.recompute_viol() == 0) {
                g_best_ones = M.ones;
                g_best_mat = M;
                g_best_desc = gname + "(vars=" + std::to_string(nvars) + ")";
            }
        }
    };
    for (int r = 0; r < R; ++r) check_best(reps[r]);

    int sweeps = 0;
    while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < seconds) {
        sweeps++;
        for (int r = 0; r < R; ++r) {
            BitMat& M = reps[r];
            auto& s = st[r];
            double invT = 1.0 / temps[r];
            double pen = pens[r];
            for (int step = 0; step < 1200; ++step) {
                if (rng.randint(5) < 3) {
                    int v = rng.randint(nvars);
                    double e0 = pen * (double)M.viol - (double)M.ones;
                    toggle_orbit(M, vars[v], s[v]);
                    double e1 = pen * (double)M.viol - (double)M.ones;
                    if (M.viol == 0 && M.ones > g_best_ones) check_best(M);
                    double dE = e1 - e0;
                    if (dE > 0.0 && rng.uniform() >= std::exp(-dE * invT)) toggle_orbit(M, vars[v], s[v]);
                } else {
                    int v1 = rng.randint(nvars), v2 = rng.randint(nvars);
                    if (v1 == v2 || s[v1] == s[v2]) continue;
                    double e0 = pen * (double)M.viol - (double)M.ones;
                    toggle_orbit(M, vars[v1], s[v1]);
                    toggle_orbit(M, vars[v2], s[v2]);
                    double e1 = pen * (double)M.viol - (double)M.ones;
                    if (M.viol == 0 && M.ones > g_best_ones) check_best(M);
                    double dE = e1 - e0;
                    if (dE > 0.0 && rng.uniform() >= std::exp(-dE * invT)) {
                        toggle_orbit(M, vars[v2], s[v2]);
                        toggle_orbit(M, vars[v1], s[v1]);
                    }
                }
            }
            if (r == 0 && M.viol == 0) {
                for (int v = 0; v < nvars; ++v) {
                    if (!s[v]) {
                        toggle_orbit(M, vars[v], s[v]);
                        if (M.viol == 0) check_best(M);
                        else toggle_orbit(M, vars[v], s[v]);
                    }
                }
            }
        }
        for (int r = (sweeps & 1); r + 1 < R; r += 2) {
            double eA = pens[r] * reps[r].viol - reps[r].ones;
            double eB = pens[r + 1] * reps[r + 1].viol - reps[r + 1].ones;
            double eA_at_B = pens[r + 1] * reps[r].viol - reps[r].ones;
            double eB_at_A = pens[r] * reps[r + 1].viol - reps[r + 1].ones;
            double arg = (eA - eB_at_A) / temps[r] + (eB - eA_at_B) / temps[r + 1];
            if (arg >= 0.0 || rng.uniform() < std::exp(arg)) {
                std::swap(reps[r], reps[r + 1]);
                std::swap(st[r], st[r + 1]);
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " m n secs_per_group out_file\n";
        return 1;
    }
    int m = std::atoi(argv[1]);
    int n = std::atoi(argv[2]);
    double secs = std::atof(argv[3]);
    std::string out_file = argv[4];

    std::vector<GroupAction> groups;
    // 1. Mixed-orbit cyclic groups Z_k for k in {4, 6, 8, 9, 10, 12, 5, 7}
    for (int k : {4, 5, 6, 7, 8, 9, 10, 12}) {
        auto rb = greedy_div_blocks(m, k, false);
        auto cb = greedy_div_blocks(n, k, false);
        groups.push_back(make_cyclic_mixed(m, n, k, rb, cb, "Z" + std::to_string(k) + "_mix"));
        if (k % 2 == 0 && k >= 6) {
            auto rb2 = greedy_div_blocks(m, k, true);
            auto cb2 = greedy_div_blocks(n, k, true);
            if (rb2 != rb || cb2 != cb)
                groups.push_back(make_cyclic_mixed(m, n, k, rb2, cb2, "Z" + std::to_string(k) + "_half"));
        }
    }
    // 2. Abelian product groups
    groups.push_back(make_product_group(m, n, 2, 2));
    groups.push_back(make_product_group(m, n, 2, 3));
    groups.push_back(make_product_group(m, n, 2, 4));
    groups.push_back(make_product_group(m, n, 3, 3));
    // 3. Dihedral groups D_k
    for (int k : {3, 4, 5, 6, 7, 8}) {
        if (m >= k && n >= k) groups.push_back(make_dihedral(m, n, k));
    }

    int nthreads = (int)std::thread::hardware_concurrency();
    if (nthreads < 2) nthreads = 4;

    for (const auto& G : groups) {
        auto vars = orbits_from_action(m, n, G);
        if (vars.size() < 15 || vars.size() > 140) continue;
        std::vector<std::thread> ths;
        for (int t = 0; t < nthreads; ++t) {
            ths.emplace_back(run_group_sa, t, m, n, std::cref(vars), std::cref(G.name), secs);
        }
        for (auto& th : ths) th.join();
    }

    if (g_best_ones > 0) {
        if (g_best_mat.recompute_viol() != 0) { std::cerr << "INTERNAL ERROR!\n"; return 2; }
        std::cout << "GROUP_BEST (" << m << "," << n << ") ones=" << g_best_ones
                  << " via " << g_best_desc << "\n";
        std::ofstream out(out_file);
        out << g_best_mat.to_string();
        return 0;
    }
    return 1;
}
