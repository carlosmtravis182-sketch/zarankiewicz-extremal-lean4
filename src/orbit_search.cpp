#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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
        ones = 0;
        viol = 0;
    }

    inline bool get(int r, int c) const { return (row[r] >> c) & 1u; }

    inline int64_t delta_add(int r, int c) const {
        uint32_t mask = col[c] & ~(1u << r);
        int64_t d = 0;
        uint32_t rr = row[r];
        while (mask) {
            int r1 = __builtin_ctz(mask);
            mask &= mask - 1;
            uint32_t m1 = rr & row[r1];
            if (__builtin_popcount(m1) < 2) continue;
            uint32_t mask2 = mask;
            while (mask2) {
                int r2 = __builtin_ctz(mask2);
                mask2 &= mask2 - 1;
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
            int r1 = __builtin_ctz(mask);
            mask &= mask - 1;
            uint32_t m1 = rr & row[r1];
            if (__builtin_popcount(m1) < 3) continue;
            uint32_t mask2 = mask;
            while (mask2) {
                int r2 = __builtin_ctz(mask2);
                mask2 &= mask2 - 1;
                int k = __builtin_popcount(m1 & row[r2]);
                if (k >= 3) d -= ((k - 1) * (k - 2)) >> 1;
            }
        }
        return d;
    }

    inline void set_one(int r, int c) {
        viol += delta_add(r, c);
        row[r] |= (1u << c);
        col[c] |= (1u << r);
        ones++;
    }

    inline void set_zero(int r, int c) {
        viol += delta_remove(r, c);
        row[r] &= ~(1u << c);
        col[c] &= ~(1u << r);
        ones--;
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
        std::string s;
        s.reserve(m * (n + 1));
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

std::vector<OrbitVar> build_orbits(int m, int n, int k, int nr_orb, int nc_orb) {
    std::vector<OrbitVar> vars;
    int fr_start = nr_orb * k;
    int fc_start = nc_orb * k;

    // 1. row orbit x col orbit -> k shifts
    for (int ro = 0; ro < nr_orb; ++ro) {
        for (int co = 0; co < nc_orb; ++co) {
            for (int s = 0; s < k; ++s) {
                OrbitVar v;
                for (int t = 0; t < k; ++t) {
                    v.cells.push_back({ro * k + t, co * k + ((t + s) % k)});
                }
                v.weight = k;
                vars.push_back(std::move(v));
            }
        }
    }
    // 2. row orbit x fixed col
    for (int ro = 0; ro < nr_orb; ++ro) {
        for (int c = fc_start; c < n; ++c) {
            OrbitVar v;
            for (int t = 0; t < k; ++t) v.cells.push_back({ro * k + t, c});
            v.weight = k;
            vars.push_back(std::move(v));
        }
    }
    // 3. fixed row x col orbit
    for (int r = fr_start; r < m; ++r) {
        for (int co = 0; co < nc_orb; ++co) {
            OrbitVar v;
            for (int t = 0; t < k; ++t) v.cells.push_back({r, co * k + t});
            v.weight = k;
            vars.push_back(std::move(v));
        }
    }
    // 4. fixed row x fixed col
    for (int r = fr_start; r < m; ++r) {
        for (int c = fc_start; c < n; ++c) {
            OrbitVar v;
            v.cells.push_back({r, c});
            v.weight = 1;
            vars.push_back(std::move(v));
        }
    }
    return vars;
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
int g_best_k = 0;
std::string g_best_desc;

void run_orbit_sa(int tid, int m, int n, int k, int nr_orb, int nc_orb,
                  int /*target_hint*/, double seconds) {
    auto vars = build_orbits(m, n, k, nr_orb, nc_orb);
    int nvars = (int)vars.size();
    if (nvars == 0) return;

    FastRNG rng(0xabcdef0123456789ULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)(k * 10007 + nr_orb * 131 + nc_orb * 17) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    static constexpr int R = 6;
    double temps[R];
    for (int r = 0; r < R; ++r) {
        temps[r] = 0.25 * std::pow(12.0 / 0.25, (double)r / (R - 1));
    }
    // Energy = viol * pen - ones (we want viol == 0 and max ones!)
    // Use adaptive penalty per replica: higher penalty at cold temperatures so viol=0 is strongly preferred
    double pens[R] = {6.0, 5.0, 4.0, 3.0, 2.5, 2.0};

    BitMat reps[R];
    std::vector<uint8_t> st[R];
    for (int r = 0; r < R; ++r) {
        reps[r].clear(m, n);
        st[r].assign(nvars, 0);
        // Greedy random valid start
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
                g_best_k = k;
                g_best_desc = "Z_" + std::to_string(k) + "(ro=" + std::to_string(nr_orb) +
                              ",co=" + std::to_string(nc_orb) + ",vars=" + std::to_string(nvars) + ")";
            }
        }
    };

    for (int r = 0; r < R; ++r) check_best(reps[r]);

    int sweeps = 0;
    while (true) {
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (el >= seconds) break;
        sweeps++;

        for (int r = 0; r < R; ++r) {
            BitMat& M = reps[r];
            auto& s = st[r];
            double invT = 1.0 / temps[r];
            double pen = pens[r];

            for (int step = 0; step < 1500; ++step) {
                // 60% single orbit toggle, 40% swap an active orbit with an inactive orbit
                if (rng.randint(5) < 3) {
                    int v = rng.randint(nvars);
                    double e0 = pen * (double)M.viol - (double)M.ones;
                    toggle_orbit(M, vars[v], s[v]);
                    double e1 = pen * (double)M.viol - (double)M.ones;
                    if (M.viol == 0 && M.ones > g_best_ones) check_best(M);
                    double dE = e1 - e0;
                    if (dE > 0.0 && rng.uniform() >= std::exp(-dE * invT)) {
                        toggle_orbit(M, vars[v], s[v]);
                    }
                } else {
                    int v1 = rng.randint(nvars);
                    int v2 = rng.randint(nvars);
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
            // Greedy polish on coldest replica if viol == 0: try adding any extra single cells!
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

        // Replica exchange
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
        std::cerr << "Usage: " << argv[0] << " m n seconds out_file [k_only]\n";
        return 1;
    }
    int m = std::atoi(argv[1]);
    int n = std::atoi(argv[2]);
    double secs_per_cfg = std::atof(argv[3]);
    std::string out_file = argv[4];
    int k_only = (argc >= 6) ? std::atoi(argv[5]) : 0;

    // Collect promising (k, nr_orb, nc_orb) symmetry groups
    struct Cfg { int k, nr, nc; };
    std::vector<Cfg> cfgs;
    for (int k = 2; k <= std::min(m, 13); ++k) {
        if (k_only && k != k_only) continue;
        int nr = m / k;
        int nc = n / k;
        int fr = m - nr * k;
        int fc = n - nc * k;
        // Prefer symmetries with small fixed sets (fr <= 3, fc <= 3)
        if (nr >= 1 && nc >= 1 && fr <= 3 && fc <= 3) {
            cfgs.push_back({k, nr, nc});
        }
    }

    int nthreads = (int)std::thread::hardware_concurrency();
    if (nthreads < 2) nthreads = 4;

    for (auto cfg : cfgs) {
        std::vector<std::thread> ths;
        for (int t = 0; t < nthreads; ++t) {
            ths.emplace_back(run_orbit_sa, t, m, n, cfg.k, cfg.nr, cfg.nc, 0, secs_per_cfg);
        }
        for (auto& th : ths) th.join();
    }

    if (g_best_ones > 0) {
        if (g_best_mat.recompute_viol() != 0) {
            std::cerr << "INTERNAL ERROR!\n";
            return 2;
        }
        std::cout << "ORBIT_BEST (" << m << "," << n << ") ones=" << g_best_ones
                  << " via " << g_best_desc << "\n";
        std::ofstream out(out_file);
        out << g_best_mat.to_string();
        return 0;
    }
    return 1;
}
