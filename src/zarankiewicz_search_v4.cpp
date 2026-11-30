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
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

static constexpr int MAXM = 20;
static constexpr int MAXN = 32;
static constexpr int MAXT = 1140; // C(20, 3) = 1140

// Precomputed triple index table and binomial delta LUTs
static uint16_t g_tid[MAXM][MAXM][MAXM];
static uint16_t g_t_r1[MAXT], g_t_r2[MAXT], g_t_r3[MAXT];
static int g_num_triples = 0;
static int g_triples_m = -1;

static int32_t ADD_COST[MAXN + 2]; // C(k+1, 3) - C(k, 3) = C(k, 2)
static int32_t REM_COST[MAXN + 2]; // C(k, 3) - C(k-1, 3) = C(k-1, 2)
static int32_t C3_LUT[MAXN + 2];   // C(k, 3)

static void init_tables(int m) {
    for (int k = 0; k <= MAXN + 1; ++k) {
        ADD_COST[k] = (k >= 2) ? (k * (k - 1)) / 2 : 0;
        REM_COST[k] = (k >= 3) ? ((k - 1) * (k - 2)) / 2 : 0;
        C3_LUT[k]   = (k >= 3) ? (k * (k - 1) * (k - 2)) / 6 : 0;
    }
    if (g_triples_m == m) return;
    g_triples_m = m;
    g_num_triples = 0;
    std::memset(g_tid, 0, sizeof(g_tid));
    for (int a = 0; a < m; ++a) {
        for (int b = a + 1; b < m; ++b) {
            for (int c = b + 1; c < m; ++c) {
                uint16_t id = (uint16_t)g_num_triples++;
                g_tid[a][b][c] = g_tid[a][c][b] = id;
                g_tid[b][a][c] = g_tid[b][c][a] = id;
                g_tid[c][a][b] = g_tid[c][b][a] = id;
                g_t_r1[id] = (uint16_t)a;
                g_t_r2[id] = (uint16_t)b;
                g_t_r3[id] = (uint16_t)c;
            }
        }
    }
}

struct FastMatrix {
    int m = 0, n = 0;
    uint32_t row[MAXM]{};
    uint32_t col[MAXN]{};
    uint8_t col_list[MAXN][MAXM]{};
    uint8_t col_pos[MAXN][MAXM]{};
    int rdeg[MAXM]{};
    int cdeg[MAXN]{};
    uint8_t tc[MAXT]{};
    uint16_t tw[MAXT]{}; // dynamic triple weights for breakout search
    int ones = 0;
    int64_t viol = 0;
    int64_t w_viol = 0;
    int64_t deg_sq = 0; // sum rdeg^2 + sum cdeg^2

    void clear(int mm, int nn) {
        m = mm; n = nn;
        std::memset(row, 0, sizeof(row));
        std::memset(col, 0, sizeof(col));
        std::memset(rdeg, 0, sizeof(rdeg));
        std::memset(cdeg, 0, sizeof(cdeg));
        std::memset(tc, 0, sizeof(tc));
        for (int t = 0; t < g_num_triples; ++t) tw[t] = 1;
        ones = 0;
        viol = 0;
        w_viol = 0;
        deg_sq = 0;
    }

    inline bool get(int r, int c) const { return (row[r] >> c) & 1u; }

    inline int64_t delta_add(int r, int c) const {
        int deg = cdeg[c];
        const uint8_t* rl = col_list[c];
        int64_t d = 0;
        for (int i = 0; i < deg; ++i) {
            const uint16_t* row_tid = g_tid[r][rl[i]];
            for (int j = i + 1; j < deg; ++j) {
                d += ADD_COST[tc[row_tid[rl[j]]]];
            }
        }
        return d;
    }

    inline int64_t delta_add_w(int r, int c) const {
        int deg = cdeg[c];
        const uint8_t* rl = col_list[c];
        int64_t d = 0;
        for (int i = 0; i < deg; ++i) {
            const uint16_t* row_tid = g_tid[r][rl[i]];
            for (int j = i + 1; j < deg; ++j) {
                uint16_t id = row_tid[rl[j]];
                int32_t ac = ADD_COST[tc[id]];
                if (ac) d += (int64_t)ac * tw[id];
            }
        }
        return d;
    }

    inline int64_t delta_remove(int r, int c) const {
        int deg = cdeg[c];
        const uint8_t* rl = col_list[c];
        int64_t d = 0;
        for (int i = 0; i < deg; ++i) {
            int r1 = rl[i];
            if (r1 == r) continue;
            const uint16_t* row_tid = g_tid[r][r1];
            for (int j = i + 1; j < deg; ++j) {
                int r2 = rl[j];
                if (r2 == r) continue;
                d -= REM_COST[tc[row_tid[r2]]];
            }
        }
        return d;
    }

    inline int64_t delta_remove_w(int r, int c) const {
        int deg = cdeg[c];
        const uint8_t* rl = col_list[c];
        int64_t d = 0;
        for (int i = 0; i < deg; ++i) {
            int r1 = rl[i];
            if (r1 == r) continue;
            const uint16_t* row_tid = g_tid[r][r1];
            for (int j = i + 1; j < deg; ++j) {
                int r2 = rl[j];
                if (r2 == r) continue;
                uint16_t id = row_tid[r2];
                int32_t rc = REM_COST[tc[id]];
                if (rc) d -= (int64_t)rc * tw[id];
            }
        }
        return d;
    }

    inline void set_one(int r, int c) {
        int deg = cdeg[c];
        uint8_t* rl = col_list[c];
        int64_t dv = 0, dw = 0;
        for (int i = 0; i < deg; ++i) {
            const uint16_t* row_tid = g_tid[r][rl[i]];
            for (int j = i + 1; j < deg; ++j) {
                uint16_t id = row_tid[rl[j]];
                uint8_t k = tc[id]++;
                int32_t ac = ADD_COST[k];
                if (ac) {
                    dv += ac;
                    dw += (int64_t)ac * tw[id];
                }
            }
        }
        viol += dv;
        w_viol += dw;
        row[r] |= (1u << c);
        col[c] |= (1u << r);
        col_pos[c][r] = (uint8_t)deg;
        rl[deg] = (uint8_t)r;
        deg_sq += 2 * rdeg[r] + 1 + 2 * deg + 1;
        rdeg[r]++;
        cdeg[c] = deg + 1;
        ones++;
    }

    inline void set_zero(int r, int c) {
        int deg = cdeg[c] - 1;
        uint8_t* rl = col_list[c];
        // Swap-and-pop r out of col_list[c]
        uint8_t pos = col_pos[c][r];
        uint8_t last = rl[deg];
        rl[pos] = last;
        col_pos[c][last] = pos;
        cdeg[c] = deg;
        rdeg[r]--;
        deg_sq -= (2 * rdeg[r] + 1 + 2 * deg + 1);

        int64_t dv = 0, dw = 0;
        for (int i = 0; i < deg; ++i) {
            const uint16_t* row_tid = g_tid[r][rl[i]];
            for (int j = i + 1; j < deg; ++j) {
                uint16_t id = row_tid[rl[j]];
                uint8_t k = tc[id]--;
                int32_t rc = REM_COST[k];
                if (rc) {
                    dv -= rc;
                    dw -= (int64_t)rc * tw[id];
                }
            }
        }
        viol += dv;
        w_viol += dw;
        row[r] &= ~(1u << c);
        col[c] &= ~(1u << r);
        ones--;
    }

    void reset_weights() {
        for (int t = 0; t < g_num_triples; ++t) tw[t] = 1;
        w_viol = viol;
    }

    void bump_violating_weights(int bump = 1, uint16_t cap = 128) {
        bool need_smooth = false;
        for (int t = 0; t < g_num_triples; ++t) {
            if (tc[t] >= 3) {
                tw[t] = (uint16_t)(tw[t] + bump);
                w_viol += (int64_t)bump * C3_LUT[tc[t]];
                if (tw[t] >= cap) need_smooth = true;
            }
        }
        if (need_smooth) {
            int64_t nw = 0;
            for (int t = 0; t < g_num_triples; ++t) {
                tw[t] = (uint16_t)((tw[t] + 1) >> 1);
                if (tc[t] >= 3) nw += (int64_t)tw[t] * C3_LUT[tc[t]];
            }
            w_viol = nw;
        }
    }

    int64_t recompute_viol_exact() const {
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

    void collect_conflict_ones(std::vector<int>& out) const {
        out.clear();
        uint32_t cbits[MAXM]{};
        for (int t = 0; t < g_num_triples; ++t) {
            if (tc[t] >= 3) {
                int r1 = g_t_r1[t], r2 = g_t_r2[t], r3 = g_t_r3[t];
                uint32_t abc = row[r1] & row[r2] & row[r3];
                cbits[r1] |= abc;
                cbits[r2] |= abc;
                cbits[r3] |= abc;
            }
        }
        for (int r = 0; r < m; ++r) {
            uint32_t bits = cbits[r];
            while (bits) {
                int c = __builtin_ctz(bits);
                bits &= bits - 1;
                out.push_back(r * n + c);
            }
        }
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
        if (lines.empty()) return false;
        int src_m = (int)lines.size();
        int src_n = (int)lines[0].size();
        clear(target_m, target_n);
        std::vector<int> ro(src_m), co(src_n);
        std::iota(ro.begin(), ro.end(), 0);
        std::iota(co.begin(), co.end(), 0);
        if (src_m > target_m) {
            std::sort(ro.begin(), ro.end(), [&](int a, int b) {
                return std::count(lines[a].begin(), lines[a].end(), '1') >
                       std::count(lines[b].begin(), lines[b].end(), '1');
            });
            ro.resize(target_m);
        }
        if (src_n > target_n) {
            std::vector<int> cd(src_n, 0);
            for (int r : ro)
                for (int c = 0; c < src_n; ++c)
                    if (lines[r][c] == '1') cd[c]++;
            std::sort(co.begin(), co.end(), [&](int a, int b) { return cd[a] > cd[b]; });
            co.resize(target_n);
        }
        for (int r = 0; r < (int)ro.size(); ++r)
            for (int c = 0; c < (int)co.size(); ++c)
                if (lines[ro[r]][co[c]] == '1') set_one(r, c);
        return true;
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

void init_balanced(FastMatrix& M, int m, int n, int target, FastRNG& rng) {
    M.clear(m, n);
    while (M.ones < target) {
        int best_idx = -1;
        int64_t best_score = (1LL << 60);
        for (int i = 0; i < m * n; ++i) {
            int r = i / n, c = i % n;
            if (M.get(r, c)) continue;
            int64_t dv = M.delta_add(r, c);
            int64_t sc = dv * 100000LL + (int64_t)(M.rdeg[r] * 130 + M.cdeg[c] * 130) + rng.randint(120);
            if (sc < best_score) { best_score = sc; best_idx = i; }
        }
        M.set_one(best_idx / n, best_idx % n);
    }
}

void init_biregular(FastMatrix& M, int m, int n, int target, FastRNG& rng) {
    M.clear(m, n);
    std::vector<int> rd(m), cd(n);
    for (int i = 0; i < m; ++i) rd[i] = target / m + (i < target % m ? 1 : 0);
    for (int j = 0; j < n; ++j) cd[j] = target / n + (j < target % n ? 1 : 0);
    std::vector<int> cols(n);
    std::iota(cols.begin(), cols.end(), 0);
    for (int r = 0; r < m; ++r) {
        for (int i = n - 1; i > 0; --i) std::swap(cols[i], cols[rng.randint(i + 1)]);
        std::stable_sort(cols.begin(), cols.end(), [&](int a, int b) {
            return cd[a] > cd[b];
        });
        for (int k = 0; k < rd[r]; ++k) { M.set_one(r, cols[k]); cd[cols[k]]--; }
    }
    for (int s = 0; s < m * n * 10; ++s) {
        int r1 = rng.randint(m), r2 = rng.randint(m);
        if (r1 == r2) continue;
        uint32_t d1 = M.row[r1] & ~M.row[r2];
        uint32_t d2 = M.row[r2] & ~M.row[r1];
        if (!d1 || !d2) continue;
        int k1 = rng.randint(__builtin_popcount(d1));
        int k2 = rng.randint(__builtin_popcount(d2));
        int c1 = 0, c2 = 0;
        for (uint32_t t = d1; ; t &= t - 1) { c1 = __builtin_ctz(t); if (k1-- == 0) break; }
        for (uint32_t t = d2; ; t &= t - 1) { c2 = __builtin_ctz(t); if (k2-- == 0) break; }
        M.set_zero(r1, c1); M.set_zero(r2, c2);
        M.set_one(r1, c2); M.set_one(r2, c1);
    }
}

void init_from_seed(FastMatrix& M, const FastMatrix& seed, int target, FastRNG& rng) {
    M = seed;
    M.reset_weights();
    while (M.ones > target) {
        int best = -1; int64_t best_d = (1LL << 60);
        for (int r = 0; r < M.m; ++r) {
            uint32_t bits = M.row[r];
            while (bits) {
                int c = __builtin_ctz(bits); bits &= bits - 1;
                int64_t d = M.delta_remove(r, c) * 100 - (M.rdeg[r] + M.cdeg[c]) * 8 + rng.randint(15);
                if (d < best_d) { best_d = d; best = r * M.n + c; }
            }
        }
        M.set_zero(best / M.n, best % M.n);
    }
    while (M.ones < target) {
        int best = -1; int64_t best_sc = (1LL << 60);
        for (int i = 0; i < M.m * M.n; ++i) {
            int r = i / M.n, c = i % M.n;
            if (M.get(r, c)) continue;
            int64_t sc = M.delta_add(r, c) * 100000LL + (int64_t)(M.rdeg[r] + M.cdeg[c]) * 140LL + rng.randint(120);
            if (sc < best_sc) { best_sc = sc; best = i; }
        }
        M.set_one(best / M.n, best % M.n);
    }
}

// Ruin-and-recreate perturbation: remove k conflicting rows (or cols) and greedily re-fill
void ruin_and_recreate(FastMatrix& M, int target, FastRNG& rng) {
    std::vector<int> conf;
    M.collect_conflict_ones(conf);
    if (conf.empty()) return;
    if (rng.randint(2) == 0) {
        // Ruin 1 or 2 rows involved in conflicts
        int num_r = 1 + rng.randint(2);
        uint32_t rmask = 0;
        for (int i = 0; i < num_r; ++i) {
            int idx = conf[rng.randint((int)conf.size())];
            rmask |= (1u << (idx / M.n));
        }
        for (int r = 0; r < M.m; ++r) {
            if ((rmask >> r) & 1u) {
                uint32_t bits = M.row[r];
                while (bits) {
                    int c = __builtin_ctz(bits); bits &= bits - 1;
                    M.set_zero(r, c);
                }
            }
        }
    } else {
        // Ruin 2 or 3 columns involved in conflicts
        int num_c = 2 + rng.randint(2);
        uint32_t cmask = 0;
        for (int i = 0; i < num_c; ++i) {
            int idx = conf[rng.randint((int)conf.size())];
            cmask |= (1u << (idx % M.n));
        }
        for (int c = 0; c < M.n; ++c) {
            if ((cmask >> c) & 1u) {
                while (M.cdeg[c] > 0) {
                    M.set_zero(M.col_list[c][0], c);
                }
            }
        }
    }
    // Greedily re-insert up to target using weighted violation + degree balance
    while (M.ones < target) {
        int best = -1;
        int64_t best_sc = (1LL << 60);
        for (int r = 0; r < M.m; ++r) {
            uint32_t zm = (~M.row[r]) & ((1u << M.n) - 1u);
            while (zm) {
                int c = __builtin_ctz(zm); zm &= zm - 1;
                int64_t sc = M.delta_add_w(r, c) * 10000LL + (int64_t)(M.rdeg[r] + M.cdeg[c]) * 50LL + rng.randint(80);
                if (sc < best_sc) { best_sc = sc; best = r * M.n + c; }
            }
        }
        M.set_one(best / M.n, best % M.n);
    }
}

std::atomic<bool> g_found{false};
std::mutex g_mtx;
FastMatrix g_solution;

inline void report_if_solved(const FastMatrix& M, int target) {
    if (M.viol == 0 && M.ones == target) {
        std::lock_guard<std::mutex> lk(g_mtx);
        if (!g_found.load() && M.recompute_viol_exact() == 0 && M.ones == target) {
            g_solution = M;
            g_found.store(true);
        }
    }
}

// Exact depth-1 micro-polisher when viol <= 4
inline bool exact_polish_1(FastMatrix& M, int target, std::vector<int>& conf) {
    if (M.viol == 0) { report_if_solved(M, target); return true; }
    if (M.viol > 4) return false;
    M.collect_conflict_ones(conf);
    for (int out_idx : conf) {
        int ro = out_idx / M.n, co = out_idx % M.n;
        if (M.viol + M.delta_remove(ro, co) > 0) continue;
        M.set_zero(ro, co);
        for (int ri = 0; ri < M.m; ++ri) {
            uint32_t zm = (~M.row[ri]) & ((1u << M.n) - 1u);
            while (zm) {
                int ci = __builtin_ctz(zm); zm &= zm - 1;
                if (ri == ro && ci == co) continue;
                if (M.delta_add(ri, ci) == 0) {
                    M.set_one(ri, ci);
                    report_if_solved(M, target);
                    return true;
                }
            }
        }
        M.set_one(ro, co);
    }
    return false;
}

// WORKER A: BREAKOUT DYNAMIC-WEIGHTING TABU + RUIN-AND-RECREATE
void worker_breakout_tabu(int tid, int m, int n, int target, double max_seconds,
                          const FastMatrix* seed_mat, bool use_seed) {
    FastRNG rng(0x123456789abcdefULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    std::vector<int> conflicts;
    conflicts.reserve(m * n);
    int tabu_out[MAXM * MAXN];
    int tabu_in[MAXM * MAXN];
    int64_t base_add_w[MAXM][MAXN];
    int64_t base_add_v[MAXM][MAXN];

    int restart = 0;
    int64_t global_min_v = (1LL << 60);
    bool use_weights = (tid != 2); // tid 0,1 use breakout dynamic weights; tid 2 uses pure tabu

    while (!g_found.load(std::memory_order_relaxed)) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= max_seconds) break;

        FastMatrix M;
        if (use_seed && (tid == 0) && (restart % 4 == 0)) {
            init_from_seed(M, *seed_mat, target, rng);
            if (restart > 0) {
                int kicks = 10 + rng.randint(25);
                for (int k = 0; k < kicks; ++k) {
                    int r1 = rng.randint(m), c1 = rng.randint(n);
                    while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                    int r2 = rng.randint(m), c2 = rng.randint(n);
                    while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                    M.set_zero(r1, c1); M.set_one(r2, c2);
                }
            }
        } else if (restart % 2 == 0) {
            init_biregular(M, m, n, target, rng);
        } else {
            init_balanced(M, m, n, target, rng);
        }
        restart++;
        if (M.viol == 0) { report_if_solved(M, target); return; }

        std::memset(tabu_out, 0, sizeof(tabu_out));
        std::memset(tabu_in, 0, sizeof(tabu_in));

        int base_tenure = 5 + tid * 3 + rng.randint(8);
        int64_t best_v = M.viol;
        int no_improve = 0;
        int plateau_cnt = 0;
        int max_no_improve = 25000 + tid * 10000;
        double deg_w = (tid == 0) ? 0.004 : ((tid == 1) ? 0.025 : 0.0);

        for (int iter = 1; iter <= 600000 && !g_found.load(std::memory_order_relaxed); ++iter) {
            if ((iter & 2047) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= max_seconds) break;
            }

            M.collect_conflict_ones(conflicts);
            if (conflicts.empty()) { report_if_solved(M, target); return; }

            // Cache base_add for all 0-cells ONCE
            for (int ri = 0; ri < m; ++ri) {
                uint32_t zmask = (~M.row[ri]) & ((1u << n) - 1u);
                while (zmask) {
                    int ci = __builtin_ctz(zmask);
                    zmask &= zmask - 1;
                    base_add_v[ri][ci] = M.delta_add(ri, ci);
                    base_add_w[ri][ci] = use_weights ? M.delta_add_w(ri, ci) : base_add_v[ri][ci];
                }
            }

            int nconf = (int)conflicts.size();
            int sample_out = std::min(nconf, (M.viol <= 12) ? nconf : 18);

            int best_out = -1, best_in = -1;
            double best_score = 1e18;
            int64_t best_dw = (1LL << 60);

            for (int s = 0; s < sample_out; ++s) {
                int out_idx = (sample_out == nconf) ? conflicts[s] : conflicts[rng.randint(nconf)];
                int ro = out_idx / n, co = out_idx % n;
                bool is_tabu_o = (iter < tabu_out[out_idx]);

                int64_t wold = M.w_viol;
                uint32_t ro_cols_before = M.row[ro];
                M.set_zero(ro, co);
                int64_t d_rem_w = M.w_viol - wold;

                for (int ri = 0; ri < m; ++ri) {
                    uint32_t zmask = (~M.row[ri]) & ((1u << n) - 1u);
                    bool same_r = (ri == ro);
                    while (zmask) {
                        int ci = __builtin_ctz(zmask);
                        zmask &= zmask - 1;
                        int in_idx = ri * n + ci;
                        if (in_idx == out_idx) continue;

                        bool affected = same_r || ((ro_cols_before >> ci) & 1u);
                        int64_t d_add_v = affected ? M.delta_add(ri, ci) : base_add_v[ri][ci];
                        int64_t new_v = M.viol + d_add_v;
                        if (new_v == 0) {
                            M.set_one(ri, ci);
                            report_if_solved(M, target);
                            return;
                        }

                        bool is_tabu = is_tabu_o || (iter < tabu_in[in_idx]);
                        if (is_tabu && new_v >= best_v) continue;

                        int64_t d_add_w = use_weights ? (affected ? M.delta_add_w(ri, ci) : base_add_w[ri][ci]) : d_add_v;
                        int64_t dw = d_rem_w + d_add_w;
                        double sc = (double)dw;
                        if (deg_w > 0.0) {
                            int dd = (M.rdeg[ri] - M.rdeg[ro]) + (M.cdeg[ci] - M.cdeg[co]);
                            sc += deg_w * dd;
                        }
                        sc += rng.uniform() * 1e-4;
                        if (sc < best_score) {
                            best_score = sc;
                            best_dw = dw;
                            best_out = out_idx;
                            best_in = in_idx;
                        }
                    }
                }
                M.set_one(ro, co);
            }

            if (best_out == -1) {
                int out_idx = conflicts[rng.randint(nconf)];
                int ri = rng.randint(m), ci = rng.randint(n);
                while (M.get(ri, ci)) { ri = rng.randint(m); ci = rng.randint(n); }
                best_out = out_idx;
                best_in = ri * n + ci;
            }

            // Breakout Dynamic Weighting: if we hit a local minimum in weighted energy, bump violating triples!
            if (use_weights && best_dw >= 0) {
                plateau_cnt++;
                if (plateau_cnt >= 4) {
                    M.bump_violating_weights(1, 96);
                    plateau_cnt = 0;
                }
            } else {
                plateau_cnt = 0;
            }

            M.set_zero(best_out / n, best_out % n);
            M.set_one(best_in / n, best_in % n);

            int tenure = base_tenure + rng.randint(10);
            tabu_in[best_out] = iter + tenure;
            tabu_out[best_in] = iter + tenure;

            if (M.viol < best_v) {
                best_v = M.viol;
                no_improve = 0;
                if (best_v < global_min_v) global_min_v = best_v;
            } else {
                no_improve++;
            }

            if (no_improve >= max_no_improve) {
                if (best_v <= 6 && rng.randint(3) != 0) {
                    ruin_and_recreate(M, target, rng);
                    if (M.viol == 0) { report_if_solved(M, target); return; }
                    if (use_weights) M.reset_weights();
                    no_improve = 0;
                } else {
                    break;
                }
            }
        }
    }

    if (tid == 0 && !g_found.load()) {
        std::cerr << "  [breakout-t0 restarts=" << restart << " min_viol=" << global_min_v << "]\n";
    }
}

// WORKER B: ULTRA-FAST 8-REPLICA PARALLEL TEMPERING SA (L1-CACHED TRIPLE TABLE)
void worker_pt_sa(int tid, int m, int n, int target, double max_seconds,
                  const FastMatrix* seed_mat, bool use_seed, bool bireg_only) {
    FastRNG rng(0xfedcba9876543210ULL ^ ((uint64_t)(tid + 71) * 0xbf58476d1ce4e5b9ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    static constexpr int R = 8;
    double base_lo = (tid % 2 == 0) ? 0.10 : 0.16;
    double base_hi = (tid % 3 == 0) ? 1.60 : 2.60;
    double temps[R];
    for (int k = 0; k < R; ++k) {
        temps[k] = base_lo * std::pow(base_hi / base_lo, (double)k / (R - 1));
    }
    double deg_pen = bireg_only ? 0.0 : ((tid == 4) ? 0.02 : ((tid == 5) ? 0.06 : 0.0));

    FastMatrix reps[R];
    std::vector<int> polish_conf;
    polish_conf.reserve(64);
    for (int k = 0; k < R; ++k) {
        if (bireg_only) {
            init_biregular(reps[k], m, n, target, rng);
        } else if (use_seed && k == 0 && (tid % 2 == 1)) {
            init_from_seed(reps[k], *seed_mat, target, rng);
        } else if (k % 2 == 0) {
            init_biregular(reps[k], m, n, target, rng);
        } else {
            init_balanced(reps[k], m, n, target, rng);
        }
        if (reps[k].viol == 0) { report_if_solved(reps[k], target); return; }
    }

    int64_t min_v = (1LL << 60);
    int sweeps = 0;
    int stagnant_sweeps = 0;
    int64_t last_best = (1LL << 60);

    while (!g_found.load(std::memory_order_relaxed)) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= max_seconds) break;
        sweeps++;

        for (int k = 0; k < R; ++k) {
            FastMatrix& M = reps[k];
            double invT = 1.0 / temps[k];
            double dp = (k == 0) ? 0.0 : deg_pen; // coldest replica optimizes pure viol!

            for (int step = 0; step < 5000; ++step) {
                if (M.viol == 0) { report_if_solved(M, target); return; }

                int move_type = bireg_only ? 0 : (step & 7);
                if (move_type <= 2) {
                    // Degree-preserving 2x2 rectangle swap (37.5%, or 100% if bireg_only)
                    int r1 = rng.randint(m), r2 = rng.randint(m);
                    if (r1 == r2) continue;
                    uint32_t d1 = M.row[r1] & ~M.row[r2];
                    uint32_t d2 = M.row[r2] & ~M.row[r1];
                    if (!d1 || !d2) continue;
                    int k1 = rng.randint(__builtin_popcount(d1));
                    int k2 = rng.randint(__builtin_popcount(d2));
                    int c1 = 0, c2 = 0;
                    for (uint32_t t = d1; ; t &= t - 1) { c1 = __builtin_ctz(t); if (k1-- == 0) break; }
                    for (uint32_t t = d2; ; t &= t - 1) { c2 = __builtin_ctz(t); if (k2-- == 0) break; }
                    int64_t vold = M.viol;
                    M.set_zero(r1, c1); M.set_zero(r2, c2);
                    M.set_one(r1, c2); M.set_one(r2, c1);
                    int64_t dv = M.viol - vold;
                    if (M.viol == 0) { report_if_solved(M, target); return; }
                    if (dv > 0 && rng.uniform() >= std::exp(-(double)dv * invT)) {
                        M.set_zero(r1, c2); M.set_zero(r2, c1);
                        M.set_one(r1, c1); M.set_one(r2, c2);
                    } else if (M.viol < min_v) {
                        min_v = M.viol;
                    }
                } else if (move_type == 3) {
                    // Row-preserving 1<->0 shift within same row (preserves row degrees!)
                    int r = rng.randint(m);
                    uint32_t ones_m = M.row[r];
                    uint32_t zeros_m = (~ones_m) & ((1u << n) - 1u);
                    if (!ones_m || !zeros_m) continue;
                    int k1 = rng.randint(__builtin_popcount(ones_m));
                    int k2 = rng.randint(__builtin_popcount(zeros_m));
                    int c1 = 0, c2 = 0;
                    for (uint32_t t = ones_m; ; t &= t - 1) { c1 = __builtin_ctz(t); if (k1-- == 0) break; }
                    for (uint32_t t = zeros_m; ; t &= t - 1) { c2 = __builtin_ctz(t); if (k2-- == 0) break; }
                    int64_t vold = M.viol, dsq_old = M.deg_sq;
                    M.set_zero(r, c1); M.set_one(r, c2);
                    if (M.viol == 0) { report_if_solved(M, target); return; }
                    double dE = (double)(M.viol - vold) + dp * (double)(M.deg_sq - dsq_old);
                    if (dE > 0.0 && rng.uniform() >= std::exp(-dE * invT)) {
                        M.set_zero(r, c2); M.set_one(r, c1);
                    } else if (M.viol < min_v) {
                        min_v = M.viol;
                    }
                } else {
                    // Conflict-biased general 1<->0 swap
                    int r1 = rng.randint(m), c1 = rng.randint(n);
                    while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                    int64_t dr = M.delta_remove(r1, c1);
                    if (dr == 0) {
                        int r1b = rng.randint(m), c1b = rng.randint(n);
                        while (!M.get(r1b, c1b)) { r1b = rng.randint(m); c1b = rng.randint(n); }
                        int64_t drb = M.delta_remove(r1b, c1b);
                        if (drb < 0) { r1 = r1b; c1 = c1b; dr = drb; }
                    }
                    int r2 = rng.randint(m), c2 = rng.randint(n);
                    while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                    int64_t vold = M.viol, dsq_old = M.deg_sq;
                    M.set_zero(r1, c1);
                    int64_t da = M.delta_add(r2, c2);
                    int64_t new_v = M.viol + da;
                    if (new_v == 0) {
                        M.set_one(r2, c2);
                        report_if_solved(M, target);
                        return;
                    }
                    int64_t ddsq = (2 * M.rdeg[r2] + 1 + 2 * M.cdeg[c2] + 1) + (M.deg_sq - dsq_old);
                    double dE = (double)(new_v - vold) + dp * (double)ddsq;
                    if (dE <= 0.0 || rng.uniform() < std::exp(-dE * invT)) {
                        M.set_one(r2, c2);
                        if (M.viol < min_v) min_v = M.viol;
                    } else {
                        M.set_one(r1, c1);
                    }
                }
            }
        }

        // Exact depth-1 micro-polish on coldest two replicas
        for (int k = 0; k < 2; ++k) {
            if (reps[k].viol > 0 && reps[k].viol <= 4) {
                if (exact_polish_1(reps[k], target, polish_conf)) return;
            }
        }

        // Replica exchange
        for (int k = (sweeps & 1); k + 1 < R; k += 2) {
            double dE = (double)(reps[k].viol - reps[k + 1].viol);
            double dBeta = (1.0 / temps[k]) - (1.0 / temps[k + 1]);
            double arg = dE * dBeta;
            if (arg >= 0.0 || rng.uniform() < std::exp(arg)) {
                std::swap(reps[k], reps[k + 1]);
            }
        }

        if (min_v < last_best) {
            last_best = min_v;
            stagnant_sweeps = 0;
        } else {
            stagnant_sweeps++;
            // Periodically inject fresh random/ruined state into hottest replica
            if (!bireg_only && stagnant_sweeps >= 60) {
                stagnant_sweeps = 0;
                if (rng.randint(2) == 0) ruin_and_recreate(reps[R - 1], target, rng);
                else init_biregular(reps[R - 1], m, n, target, rng);
            }
        }
    }

    if ((tid == 3 || tid == 7) && !g_found.load()) {
        std::cerr << "  [pt-sa-t" << tid << (bireg_only ? "-bireg" : "")
                  << " sweeps=" << sweeps << " min_viol=" << min_v << "]\n";
    }
}

void self_test() {
    init_tables(16);
    FastRNG rng(20261126ULL);
    FastMatrix M;
    init_biregular(M, 16, 23, 164, rng);
    if (M.ones != 164 || M.viol != M.recompute_viol_exact()) {
        std::cerr << "SELF TEST 1 FAILED\n"; std::exit(1);
    }
    // 2000 random moves + weight bumps verifying exact agreement
    for (int i = 0; i < 2000; ++i) {
        if ((i & 255) == 0) M.bump_violating_weights(1, 64);
        int r1 = rng.randint(16), c1 = rng.randint(23);
        while (!M.get(r1, c1)) { r1 = rng.randint(16); c1 = rng.randint(23); }
        int r2 = rng.randint(16), c2 = rng.randint(23);
        while (M.get(r2, c2)) { r2 = rng.randint(16); c2 = rng.randint(23); }
        int64_t dr = M.delta_remove(r1, c1);
        int64_t drw = M.delta_remove_w(r1, c1);
        int64_t v0 = M.viol, w0 = M.w_viol;
        M.set_zero(r1, c1);
        if (M.viol != v0 + dr || M.w_viol != w0 + drw) {
            std::cerr << "SELF TEST REMOVE FAILED at " << i << "\n"; std::exit(1);
        }
        int64_t da = M.delta_add(r2, c2);
        int64_t daw = M.delta_add_w(r2, c2);
        v0 = M.viol; w0 = M.w_viol;
        M.set_one(r2, c2);
        if (M.viol != v0 + da || M.w_viol != w0 + daw) {
            std::cerr << "SELF TEST ADD FAILED at " << i << "\n"; std::exit(1);
        }
    }
    if (M.viol != M.recompute_viol_exact()) {
        std::cerr << "SELF TEST FINAL VIOL MISMATCH\n"; std::exit(1);
    }
    // Verify deg_sq exactness
    int64_t dsq = 0;
    for (int r = 0; r < 16; ++r) dsq += (int64_t)M.rdeg[r] * M.rdeg[r];
    for (int c = 0; c < 23; ++c) dsq += (int64_t)M.cdeg[c] * M.cdeg[c];
    if (dsq != M.deg_sq) {
        std::cerr << "SELF TEST DEG_SQ MISMATCH\n"; std::exit(1);
    }
    // Verify cache invariance for weighted delta_add_w
    int ro = 0, co = 0;
    while (!M.get(ro, co)) { co++; if (co == 23) { co = 0; ro++; } }
    uint32_t ro_cols_before = M.row[ro];
    int64_t bw[MAXM][MAXN]{};
    for (int r = 0; r < 16; ++r)
        for (int c = 0; c < 23; ++c)
            if (!M.get(r, c)) bw[r][c] = M.delta_add_w(r, c);
    M.set_zero(ro, co);
    for (int r = 0; r < 16; ++r)
        for (int c = 0; c < 23; ++c)
            if (!M.get(r, c) && r != ro && !((ro_cols_before >> c) & 1u)) {
                if (M.delta_add_w(r, c) != bw[r][c]) {
                    std::cerr << "SELF TEST WEIGHTED CACHE INVARIANCE FAILED\n";
                    std::exit(1);
                }
            }
}

int main(int argc, char** argv) {
    self_test();
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " m n target_ones seconds [out_file] [seed_file]\n";
        return 1;
    }
    int m = std::atoi(argv[1]);
    int n = std::atoi(argv[2]);
    int target = std::atoi(argv[3]);
    double max_seconds = std::atof(argv[4]);
    std::string out_file = (argc >= 6) ? argv[5] : "";
    std::string seed_file = (argc >= 7) ? argv[6] : "";

    if (m > MAXM || n > MAXN) {
        std::cerr << "Dimensions exceed MAXM=" << MAXM << " MAXN=" << MAXN << "\n";
        return 1;
    }
    init_tables(m);

    FastMatrix seed_mat;
    bool use_seed = false;
    if (!seed_file.empty()) {
        use_seed = seed_mat.load_from_file(seed_file, m, n);
    }

    int nthreads = (int)std::thread::hardware_concurrency();
    if (nthreads < 2) nthreads = 4;

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::thread> threads;
    for (int t = 0; t < nthreads; ++t) {
        if (t < 3) {
            threads.emplace_back(worker_breakout_tabu, t, m, n, target, max_seconds, &seed_mat, use_seed);
        } else if (t == nthreads - 1) {
            threads.emplace_back(worker_pt_sa, t, m, n, target, max_seconds, &seed_mat, false, true);
        } else {
            threads.emplace_back(worker_pt_sa, t, m, n, target, max_seconds, &seed_mat, use_seed, false);
        }
    }
    for (auto& th : threads) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (g_found.load()) {
        int64_t check = g_solution.recompute_viol_exact();
        if (check != 0 || g_solution.ones != target) {
            std::cerr << "INTERNAL ERROR: verification failed!\n";
            return 2;
        }
        std::cout << "FOUND (" << m << "," << n << ") >= " << target << " in " << elapsed << "s\n";
        if (!out_file.empty()) {
            std::ofstream out(out_file);
            out << g_solution.to_string();
        }
        return 0;
    } else {
        std::cout << "NOT_FOUND (" << m << "," << n << ") target=" << target << " in " << elapsed << "s\n";
        return 3;
    }
}
