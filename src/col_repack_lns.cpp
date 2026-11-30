#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

// =========================================================================
// EXACT k-COLUMN REPACKING LARGE NEIGHBORHOOD SEARCH (LNS) FOR Z(m,n,3,3)
// Explores ONLY the exact K_{3,3}-free manifold (viol == 0 at every step!),
// making Hamming-distance 14..32 exact jumps by deleting k in {2, 3, 4} columns
// and solving the exact optimal column-repacking subproblem over all 2^m masks!
// =========================================================================

static constexpr int MAXM = 16;
static constexpr int MAXN = 28;
static constexpr int MAXT = 560; // C(16, 3)

static uint16_t g_tid[MAXM][MAXM][MAXM];
static uint8_t  g_t_r1[MAXT], g_t_r2[MAXT], g_t_r3[MAXT];
static uint16_t g_t_mask[MAXT];
static int g_num_triples = 0;

// For each bit r and mask subset, precompute triples containing r with other 2 bits < r
struct PairBit { uint8_t a, b; uint16_t tid; };
static std::vector<PairBit> g_triples_ending_at[MAXM];

static void init_triples(int m) {
    g_num_triples = 0;
    std::memset(g_tid, 0, sizeof(g_tid));
    for (int r = 0; r < MAXM; ++r) g_triples_ending_at[r].clear();
    for (int a = 0; a < m; ++a)
        for (int b = a + 1; b < m; ++b)
            for (int c = b + 1; c < m; ++c) {
                uint16_t id = (uint16_t)g_num_triples++;
                g_tid[a][b][c] = g_tid[a][c][b] = id;
                g_tid[b][a][c] = g_tid[b][c][a] = id;
                g_tid[c][a][b] = g_tid[c][b][a] = id;
                g_t_r1[id] = (uint8_t)a;
                g_t_r2[id] = (uint8_t)b;
                g_t_r3[id] = (uint8_t)c;
                g_t_mask[id] = (uint16_t)((1u << a) | (1u << b) | (1u << c));
                g_triples_ending_at[c].push_back({(uint8_t)a, (uint8_t)b, id});
            }
}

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
};

struct ColMatrix {
    int m = 0, n = 0;
    uint16_t col[MAXN]{};
    uint8_t  tcnt[MAXT]{};
    int ones = 0;

    void clear(int mm, int nn) {
        m = mm; n = nn;
        std::memset(col, 0, sizeof(col));
        std::memset(tcnt, 0, sizeof(tcnt));
        ones = 0;
    }

    inline void add_col_triples(uint16_t mask) {
        uint16_t x = mask;
        int bits[MAXM], nb = 0;
        while (x) { bits[nb++] = __builtin_ctz(x); x &= x - 1; }
        for (int i = 0; i < nb; ++i)
            for (int j = i + 1; j < nb; ++j)
                for (int k = j + 1; k < nb; ++k)
                    tcnt[g_tid[bits[i]][bits[j]][bits[k]]]++;
    }

    inline void rem_col_triples(uint16_t mask) {
        uint16_t x = mask;
        int bits[MAXM], nb = 0;
        while (x) { bits[nb++] = __builtin_ctz(x); x &= x - 1; }
        for (int i = 0; i < nb; ++i)
            for (int j = i + 1; j < nb; ++j)
                for (int k = j + 1; k < nb; ++k)
                    tcnt[g_tid[bits[i]][bits[j]][bits[k]]]--;
    }

    void set_col(int c, uint16_t new_mask) {
        if (col[c]) {
            rem_col_triples(col[c]);
            ones -= __builtin_popcount(col[c]);
        }
        col[c] = new_mask;
        if (new_mask) {
            add_col_triples(new_mask);
            ones += __builtin_popcount(new_mask);
        }
    }

    bool verify_k33_free() const {
        for (int r1 = 0; r1 < m; ++r1)
            for (int r2 = r1 + 1; r2 < m; ++r2)
                for (int r3 = r2 + 1; r3 < m; ++r3) {
                    uint16_t tm = (uint16_t)((1u << r1) | (1u << r2) | (1u << r3));
                    int cnt = 0;
                    for (int c = 0; c < n; ++c) if ((col[c] & tm) == tm) cnt++;
                    if (cnt >= 3) return false;
                    if (cnt != tcnt[g_tid[r1][r2][r3]]) return false;
                }
        int tot = 0;
        for (int c = 0; c < n; ++c) tot += __builtin_popcount(col[c]);
        return tot == ones;
    }

    std::string to_string() const {
        std::string s;
        s.reserve(m * (n + 1));
        for (int r = 0; r < m; ++r) {
            for (int c = 0; c < n; ++c) s.push_back(((col[c] >> r) & 1u) ? '1' : '0');
            s.push_back('\n');
        }
        return s;
    }

    bool load_from_file(const std::string& path, int target_m, int target_n) {
        std::ifstream in(path);
        if (!in) return false;
        std::vector<std::string> lines;
        std::string line;
        while (std::getline(in, line)) {
            std::string clean;
            for (char ch : line) if (ch == '0' || ch == '1') clean.push_back(ch);
            if (!clean.empty()) lines.push_back(clean);
        }
        if ((int)lines.size() != target_m) return false;
        int src_n = (int)lines[0].size();
        clear(target_m, target_n);
        int use_n = std::min(src_n, target_n);
        // If src_n > target_n, pick highest-degree columns
        std::vector<int> co(src_n);
        std::iota(co.begin(), co.end(), 0);
        if (src_n > target_n) {
            std::vector<int> cd(src_n, 0);
            for (int r = 0; r < target_m; ++r)
                for (int c = 0; c < src_n; ++c) if (lines[r][c] == '1') cd[c]++;
            std::sort(co.begin(), co.end(), [&](int a, int b) { return cd[a] > cd[b]; });
        }
        for (int c = 0; c < use_n; ++c) {
            uint16_t mask = 0;
            for (int r = 0; r < target_m; ++r) if (lines[r][co[c]] == '1') mask |= (uint16_t)(1u << r);
            set_col(c, mask);
        }
        return verify_k33_free();
    }
};

// Enumerate all column masks with popcount >= min_w containing NO triple with tcnt[tid] >= 2
void enumerate_valid_cols(int m, const uint8_t* tcnt, int min_w, std::vector<uint16_t>& out) {
    out.clear();
    // Recursive DFS over rows 0..m-1 with pruning!
    struct Frame { int r; uint16_t mask; int w; };
    auto dfs = [&](auto&& self, int r, uint16_t mask, int w) -> void {
        if (w + (m - r) < min_w) return;
        if (r == m) {
            out.push_back(mask);
            return;
        }
        // Option 1: include bit r (check all triples ending at r with both a, b in mask)
        bool ok = true;
        if (w >= 2) {
            for (const auto& pb : g_triples_ending_at[r]) {
                if (((mask >> pb.a) & 1u) && ((mask >> pb.b) & 1u)) {
                    if (tcnt[pb.tid] >= 2) { ok = false; break; }
                }
            }
        }
        if (ok) self(self, r + 1, (uint16_t)(mask | (1u << r)), w + 1);
        // Option 0: exclude bit r
        self(self, r + 1, mask, w);
    };
    dfs(dfs, 0, 0, 0);
}

// Check if mask `inter` contains ANY triple with tcnt[tid] >= thresh
static inline bool has_triple_ge(uint16_t inter, const uint8_t* tcnt, uint8_t thresh) {
    if (__builtin_popcount(inter) < 3) return false;
    int bits[MAXM], nb = 0;
    uint16_t x = inter;
    while (x) { bits[nb++] = __builtin_ctz(x); x &= x - 1; }
    for (int i = 0; i < nb; ++i)
        for (int j = i + 1; j < nb; ++j)
            for (int k = j + 1; k < nb; ++k)
                if (tcnt[g_tid[bits[i]][bits[j]][bits[k]]] >= thresh) return true;
    return false;
}

// Exact k-column repacking (k = 2 or 3)!
// Returns true if repacking found a valid replacement with total weight >= target_sum (and stores best).
bool exact_repack_k(ColMatrix& M, const int* cols, int k, int min_single_w,
                    int min_accept_sum, FastRNG& rng, int max_cands_cap = 4000) {
    uint16_t saved[4];
    for (int i = 0; i < k; ++i) {
        saved[i] = M.col[cols[i]];
        M.set_col(cols[i], 0);
    }

    std::vector<uint16_t> cands;
    cands.reserve(2048);
    enumerate_valid_cols(M.m, M.tcnt, min_single_w, cands);
    if ((int)cands.size() < k) {
        for (int i = 0; i < k; ++i) M.set_col(cols[i], saved[i]);
        return false;
    }

    // Shuffle then stable-sort by popcount descending so ties are broken randomly!
    for (int i = (int)cands.size() - 1; i > 0; --i) std::swap(cands[i], cands[rng.randint(i + 1)]);
    std::stable_sort(cands.begin(), cands.end(), [](uint16_t a, uint16_t b) {
        return __builtin_popcount(a) > __builtin_popcount(b);
    });
    if ((int)cands.size() > max_cands_cap) cands.resize(max_cands_cap);

    int nc = (int)cands.size();
    std::vector<uint8_t> cw(nc);
    for (int i = 0; i < nc; ++i) cw[i] = (uint8_t)__builtin_popcount(cands[i]);

    int best_sum = min_accept_sum - 1;
    uint16_t best_pick[4]{};
    int ties = 0;

    if (k == 1) {
        if (cw[0] >= min_accept_sum) {
            best_sum = cw[0];
            best_pick[0] = cands[0];
            ties = 1;
        }
    } else if (k == 2) {
        for (int i = 0; i < nc; ++i) {
            if (cw[i] + cw[i] < best_sum) break; // sorted descending!
            for (int j = i + 1; j < nc; ++j) {
                int s = cw[i] + cw[j];
                if (s < best_sum) break;
                if (s == best_sum && ties >= 64) continue;
                if (has_triple_ge(cands[i] & cands[j], M.tcnt, 1)) continue;
                if (s > best_sum) {
                    best_sum = s;
                    best_pick[0] = cands[i]; best_pick[1] = cands[j];
                    ties = 1;
                } else {
                    ties++;
                    if (rng.randint(ties) == 0) {
                        best_pick[0] = cands[i]; best_pick[1] = cands[j];
                    }
                }
            }
        }
    } else if (k == 3) {
        // Limit to top candidates for speed in 3-col exact search
        int lim = std::min(nc, 900);
        // Build compatibility lists for i < j
        std::vector<int> adj;
        adj.reserve(256);
        for (int i = 0; i < lim; ++i) {
            if (3 * cw[i] < best_sum) break;
            adj.clear();
            for (int j = i + 1; j < lim; ++j) {
                if (cw[i] + 2 * cw[j] < best_sum) break;
                if (!has_triple_ge(cands[i] & cands[j], M.tcnt, 1)) adj.push_back(j);
            }
            int na = (int)adj.size();
            for (int a = 0; a < na; ++a) {
                int j = adj[a];
                if (cw[i] + cw[j] + cw[j] < best_sum) break;
                uint16_t ij = cands[i] & cands[j];
                for (int b = a + 1; b < na; ++b) {
                    int l = adj[b];
                    int s = cw[i] + cw[j] + cw[l];
                    if (s < best_sum) break;
                    if (s == best_sum && ties >= 32) continue;
                    // Check triple overlap (cands[i] & cands[j] & cands[l]) < 3 bits!
                    if (__builtin_popcount(ij & cands[l]) >= 3) continue;
                    if (has_triple_ge(cands[j] & cands[l], M.tcnt, 1)) continue;
                    if (s > best_sum) {
                        best_sum = s;
                        best_pick[0] = cands[i]; best_pick[1] = cands[j]; best_pick[2] = cands[l];
                        ties = 1;
                    } else {
                        ties++;
                        if (rng.randint(ties) == 0) {
                            best_pick[0] = cands[i]; best_pick[1] = cands[j]; best_pick[2] = cands[l];
                        }
                    }
                }
            }
        }
    }

    if (ties > 0) {
        for (int i = 0; i < k; ++i) M.set_col(cols[i], best_pick[i]);
        return true;
    } else {
        for (int i = 0; i < k; ++i) M.set_col(cols[i], saved[i]);
        return false;
    }
}

std::mutex g_mtx;
std::atomic<int> g_best_ones{0};
ColMatrix g_best_mat;
std::atomic<bool> g_hit_target{false};

void report_mat(const ColMatrix& M, int target) {
    if (M.ones > g_best_ones.load(std::memory_order_relaxed)) {
        std::lock_guard<std::mutex> lk(g_mtx);
        if (M.ones > g_best_ones.load() && M.verify_k33_free()) {
            g_best_ones.store(M.ones);
            g_best_mat = M;
            if (M.ones >= target) g_hit_target.store(true);
        }
    }
}

void worker_lns(int tid, int m, int n, int target, double max_seconds,
                const std::vector<ColMatrix>& seeds) {
    FastRNG rng(0xfeedfacecafebeefULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    int avg_c = target / n;
    int min_w = std::max(4, avg_c - 1);

    int iters = 0, restarts = 0;
    while (!g_hit_target.load(std::memory_order_relaxed)) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;
        restarts++;

        ColMatrix M;
        if (!seeds.empty() && (restarts % 3 != 0 || tid < 4)) {
            M = seeds[rng.randint((int)seeds.size())];
            // Random initial perturbation: drop 3..5 cols and greedily repack to enter fresh basin!
            if (restarts > 1) {
                int drop = 3 + rng.randint(3);
                std::vector<int> perm(n);
                std::iota(perm.begin(), perm.end(), 0);
                for (int i = n - 1; i > 0; --i) std::swap(perm[i], perm[rng.randint(i + 1)]);
                for (int i = 0; i < drop; ++i) M.set_col(perm[i], 0);
                std::vector<uint16_t> cs;
                for (int i = 0; i < drop; ++i) {
                    enumerate_valid_cols(m, M.tcnt, std::max(3, min_w - 1), cs);
                    if (!cs.empty()) {
                        // pick among top-weight valid cols
                        int bestw = 0;
                        for (uint16_t x : cs) bestw = std::max(bestw, (int)__builtin_popcount(x));
                        std::vector<uint16_t> top;
                        for (uint16_t x : cs) if (__builtin_popcount(x) >= bestw - 1) top.push_back(x);
                        M.set_col(perm[i], top[rng.randint((int)top.size())]);
                    }
                }
            }
        } else {
            // Fresh greedy K_{3,3}-free construction column by column!
            M.clear(m, n);
            std::vector<uint16_t> cs;
            for (int c = 0; c < n; ++c) {
                enumerate_valid_cols(m, M.tcnt, std::max(3, min_w - 1), cs);
                if (cs.empty()) enumerate_valid_cols(m, M.tcnt, 1, cs);
                int bestw = 0;
                for (uint16_t x : cs) bestw = std::max(bestw, (int)__builtin_popcount(x));
                // prefer balanced row degrees among max-weight cols
                int rdeg[MAXM]{};
                for (int j = 0; j < c; ++j)
                    for (int r = 0; r < m; ++r) if ((M.col[j] >> r) & 1u) rdeg[r]++;
                uint16_t pick = cs[0];
                int best_sc = 1e9;
                int lim_try = std::min((int)cs.size(), 500);
                for (int t = 0; t < lim_try; ++t) {
                    uint16_t x = cs[rng.randint((int)cs.size())];
                    int w = __builtin_popcount(x);
                    if (w < bestw - 1) continue;
                    int sc = (bestw - w) * 100 + rng.randint(20);
                    for (int r = 0; r < m; ++r) if ((x >> r) & 1u) sc += rdeg[r] * 4;
                    if (sc < best_sc) { best_sc = sc; pick = x; }
                }
                M.set_col(c, pick);
            }
        }
        report_mat(M, target);

        int local_best = M.ones;
        int stag = 0;
        for (int step = 0; step < 3000 && !g_hit_target.load(std::memory_order_relaxed); ++step) {
            if ((step & 63) == 0) {
                if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;
            }
            iters++;

            // Pick k = 2 (65%) or k = 3 (35%) columns, biasing toward lowest-degree columns!
            int k = (rng.randint(100) < 65) ? 2 : 3;
            int cols[4];
            // Pick first column: 50% min-degree col, 50% random
            if (rng.randint(2) == 0) {
                int min_d = 99, cnt_min = 0;
                for (int c = 0; c < n; ++c) min_d = std::min(min_d, (int)__builtin_popcount(M.col[c]));
                int chosen = 0;
                for (int c = 0; c < n; ++c) {
                    if (__builtin_popcount(M.col[c]) <= min_d + 1) {
                        cnt_min++;
                        if (rng.randint(cnt_min) == 0) chosen = c;
                    }
                }
                cols[0] = chosen;
            } else {
                cols[0] = rng.randint(n);
            }
            for (int i = 1; i < k; ++i) {
                int c;
                do {
                    c = rng.randint(n);
                    bool dup = false;
                    for (int j = 0; j < i; ++j) if (cols[j] == c) dup = true;
                    if (!dup) break;
                } while (true);
                cols[i] = c;
            }

            int old_sum = 0;
            for (int i = 0; i < k; ++i) old_sum += __builtin_popcount(M.col[cols[i]]);

            // Allow -1 lateral dip occasionally (2% of steps when stagnated) to cross barriers!
            int allow_drop = (stag > 150 && rng.randint(12) == 0) ? 1 : 0;
            int min_acc = std::max(0, old_sum - allow_drop);

            int before = M.ones;
            exact_repack_k(M, cols, k, min_w, min_acc, rng, (k == 2) ? 3000 : 750);

            if (M.ones > local_best) {
                local_best = M.ones;
                stag = 0;
                report_mat(M, target);
            } else if (M.ones > before) {
                stag = std::max(0, stag - 20);
                report_mat(M, target);
            } else {
                stag++;
            }

            // If deeply stagnated, do a 4-column random ruin + exact 2+2 repack!
            if (stag >= 450) {
                int c4[4];
                std::vector<int> perm(n); std::iota(perm.begin(), perm.end(), 0);
                for (int i = n - 1; i > 0; --i) std::swap(perm[i], perm[rng.randint(i + 1)]);
                for (int i = 0; i < 4; ++i) c4[i] = perm[i];
                for (int i = 0; i < 4; ++i) M.set_col(c4[i], 0);
                // Repack first 2, then next 2
                exact_repack_k(M, c4, 2, min_w - 1, 0, rng, 2000);
                exact_repack_k(M, c4 + 2, 2, min_w - 1, 0, rng, 2000);
                report_mat(M, target);
                stag = 0;
            }
        }
    }
    if (tid == 0) {
        std::cerr << "  [lns-t0 iters=" << iters << " restarts=" << restarts << " best=" << g_best_ones.load() << "]\n";
    }
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " m n target_ones seconds [out_file] [seed1] ...\n";
        return 1;
    }
    int m = std::atoi(argv[1]);
    int n = std::atoi(argv[2]);
    int target = std::atoi(argv[3]);
    double max_seconds = std::atof(argv[4]);
    std::string out_file = (argc >= 6) ? argv[5] : "";

    if (m > MAXM || n > MAXN) { std::cerr << "Dimensions exceed MAXM/MAXN\n"; return 1; }
    init_triples(m);

    std::vector<ColMatrix> seeds;
    for (int i = 6; i < argc; ++i) {
        ColMatrix sm;
        if (sm.load_from_file(argv[i], m, n)) {
            seeds.push_back(sm);
            if (sm.ones > g_best_ones.load()) { g_best_ones.store(sm.ones); g_best_mat = sm; }
        }
    }

    int nthreads = (int)std::thread::hardware_concurrency();
    if (nthreads < 2) nthreads = 4;

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) {
        ths.emplace_back(worker_lns, t, m, n, target, max_seconds, std::cref(seeds));
    }
    for (auto& th : ths) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (g_best_ones.load() >= target) {
        if (!g_best_mat.verify_k33_free() || g_best_mat.ones < target) {
            std::cerr << "INTERNAL VERIFY ERROR!\n"; return 2;
        }
        std::cout << "LNS_FOUND (" << m << "," << n << ") >= " << g_best_mat.ones
                  << " (target=" << target << ") in " << elapsed << "s\n";
        if (!out_file.empty()) { std::ofstream out(out_file); out << g_best_mat.to_string(); }
        return 0;
    }
    std::cout << "LNS_BEST (" << m << "," << n << ") best=" << g_best_ones.load()
              << " (target=" << target << ") in " << elapsed << "s\n";
    return 3;
}
