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

static constexpr int MAXM = 18;
static constexpr int MAXN = 32;
static constexpr int MAXT = 816; // C(18, 3) = 816

static uint16_t g_tid[MAXM][MAXM][MAXM];
static uint16_t g_t_r1[MAXT], g_t_r2[MAXT], g_t_r3[MAXT];
static int g_num_triples = 0;
static int g_triples_m = -1;

static int32_t ADD_COST[MAXN + 2];
static int32_t REM_COST[MAXN + 2];
static int32_t C3_LUT[MAXN + 2];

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

// =========================================================================
// ULTRA-COMPACT BITMASK MATRIX (~420 bytes, L1-hot, zero auxiliary overhead)
// =========================================================================
struct BitMatrix {
    int m = 0, n = 0;
    uint32_t row[MAXM]{};
    uint32_t col[MAXN]{};
    int rdeg[MAXM]{};
    int cdeg[MAXN]{};
    int ones = 0;
    int64_t viol = 0;
    int64_t deg_sq = 0;

    void clear(int mm, int nn) {
        m = mm; n = nn;
        std::memset(row, 0, sizeof(row));
        std::memset(col, 0, sizeof(col));
        std::memset(rdeg, 0, sizeof(rdeg));
        std::memset(cdeg, 0, sizeof(cdeg));
        ones = 0; viol = 0; deg_sq = 0;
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

    inline void set_one_known(int r, int c, int64_t dv) {
        viol += dv;
        row[r] |= (1u << c);
        col[c] |= (1u << r);
        deg_sq += 2 * rdeg[r] + 1 + 2 * cdeg[c] + 1;
        rdeg[r]++; cdeg[c]++; ones++;
    }

    inline void set_zero_known(int r, int c, int64_t dv) {
        viol += dv;
        row[r] &= ~(1u << c);
        col[c] &= ~(1u << r);
        rdeg[r]--; cdeg[c]--; ones--;
        deg_sq -= (2 * rdeg[r] + 1 + 2 * cdeg[c] + 1);
    }

    inline void set_one(int r, int c) { set_one_known(r, c, delta_add(r, c)); }
    inline void set_zero(int r, int c) { set_zero_known(r, c, delta_remove(r, c)); }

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

    void collect_conflict_ones(std::vector<int>& out) const {
        out.clear();
        uint32_t cbits[MAXM]{};
        for (int r1 = 0; r1 < m; ++r1) {
            uint32_t a = row[r1];
            for (int r2 = r1 + 1; r2 < m; ++r2) {
                uint32_t ab = a & row[r2];
                if (__builtin_popcount(ab) < 3) continue;
                for (int r3 = r2 + 1; r3 < m; ++r3) {
                    uint32_t abc = ab & row[r3];
                    if (__builtin_popcount(abc) >= 3) {
                        cbits[r1] |= abc; cbits[r2] |= abc; cbits[r3] |= abc;
                    }
                }
            }
        }
        for (int r = 0; r < m; ++r) {
            uint32_t bits = cbits[r];
            while (bits) {
                int c = __builtin_ctz(bits); bits &= bits - 1;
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

// =========================================================================
// WEIGHTED BREAKOUT MATRIX (for Dynamic Clause Weighting Tabu / Ruin-Recreate)
// =========================================================================
struct WeightedMatrix {
    int m = 0, n = 0;
    uint32_t row[MAXM]{};
    uint32_t col[MAXN]{};
    uint8_t col_list[MAXN][MAXM]{};
    uint8_t col_pos[MAXN][MAXM]{};
    int rdeg[MAXM]{};
    int cdeg[MAXN]{};
    uint8_t tc[MAXT]{};
    uint16_t tw[MAXT]{};
    int ones = 0;
    int64_t viol = 0;
    int64_t w_viol = 0;

    void clear(int mm, int nn) {
        m = mm; n = nn;
        std::memset(row, 0, sizeof(row));
        std::memset(col, 0, sizeof(col));
        std::memset(rdeg, 0, sizeof(rdeg));
        std::memset(cdeg, 0, sizeof(cdeg));
        std::memset(tc, 0, sizeof(tc));
        for (int t = 0; t < g_num_triples; ++t) tw[t] = 1;
        ones = 0; viol = 0; w_viol = 0;
    }

    void from_bitmatrix(const BitMatrix& B) {
        clear(B.m, B.n);
        for (int r = 0; r < B.m; ++r)
            for (int c = 0; c < B.n; ++c)
                if (B.get(r, c)) set_one(r, c);
    }

    BitMatrix to_bitmatrix() const {
        BitMatrix B;
        B.clear(m, n);
        for (int r = 0; r < m; ++r)
            for (int c = 0; c < n; ++c)
                if (get(r, c)) B.set_one(r, c);
        return B;
    }

    inline bool get(int r, int c) const { return (row[r] >> c) & 1u; }

    inline int64_t delta_add(int r, int c) const {
        int deg = cdeg[c];
        const uint8_t* rl = col_list[c];
        int64_t d = 0;
        for (int i = 0; i < deg; ++i) {
            const uint16_t* row_tid = g_tid[r][rl[i]];
            for (int j = i + 1; j < deg; ++j) d += ADD_COST[tc[row_tid[rl[j]]]];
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
                if (ac) { dv += ac; dw += (int64_t)ac * tw[id]; }
            }
        }
        viol += dv; w_viol += dw;
        row[r] |= (1u << c); col[c] |= (1u << r);
        col_pos[c][r] = (uint8_t)deg; rl[deg] = (uint8_t)r;
        rdeg[r]++; cdeg[c] = deg + 1; ones++;
    }

    inline void set_zero(int r, int c) {
        int deg = cdeg[c] - 1;
        uint8_t* rl = col_list[c];
        uint8_t pos = col_pos[c][r];
        uint8_t last = rl[deg];
        rl[pos] = last; col_pos[c][last] = pos;
        cdeg[c] = deg; rdeg[r]--;
        int64_t dv = 0, dw = 0;
        for (int i = 0; i < deg; ++i) {
            const uint16_t* row_tid = g_tid[r][rl[i]];
            for (int j = i + 1; j < deg; ++j) {
                uint16_t id = row_tid[rl[j]];
                uint8_t k = tc[id]--;
                int32_t rc = REM_COST[k];
                if (rc) { dv -= rc; dw -= (int64_t)rc * tw[id]; }
            }
        }
        viol += dv; w_viol += dw;
        row[r] &= ~(1u << c); col[c] &= ~(1u << r); ones--;
    }

    void reset_weights() {
        for (int t = 0; t < g_num_triples; ++t) tw[t] = 1;
        w_viol = viol;
    }

    void bump_violating_weights(int bump = 1, uint16_t cap = 96) {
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

    void collect_conflict_ones(std::vector<int>& out) const {
        out.clear();
        uint32_t cbits[MAXM]{};
        for (int t = 0; t < g_num_triples; ++t) {
            if (tc[t] >= 3) {
                int r1 = g_t_r1[t], r2 = g_t_r2[t], r3 = g_t_r3[t];
                uint32_t abc = row[r1] & row[r2] & row[r3];
                cbits[r1] |= abc; cbits[r2] |= abc; cbits[r3] |= abc;
            }
        }
        for (int r = 0; r < m; ++r) {
            uint32_t bits = cbits[r];
            while (bits) {
                int c = __builtin_ctz(bits); bits &= bits - 1;
                out.push_back(r * n + c);
            }
        }
    }
};

// Initializers on BitMatrix
void init_balanced(BitMatrix& M, int m, int n, int target, FastRNG& rng) {
    M.clear(m, n);
    while (M.ones < target) {
        int best_idx = -1; int64_t best_score = (1LL << 60);
        for (int i = 0; i < m * n; ++i) {
            int r = i / n, c = i % n;
            if (M.get(r, c)) continue;
            int64_t sc = M.delta_add(r, c) * 100000LL + (int64_t)(M.rdeg[r] + M.cdeg[c]) * 130LL + rng.randint(120);
            if (sc < best_score) { best_score = sc; best_idx = i; }
        }
        M.set_one(best_idx / n, best_idx % n);
    }
}

void init_biregular(BitMatrix& M, int m, int n, int target, FastRNG& rng) {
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

void init_from_seed(BitMatrix& M, const BitMatrix& seed, int target, FastRNG& rng) {
    M = seed;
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

void ruin_and_recreate_w(WeightedMatrix& M, int target, FastRNG& rng) {
    std::vector<int> conf;
    M.collect_conflict_ones(conf);
    if (conf.empty()) return;
    if (rng.randint(2) == 0) {
        int num_r = 1 + rng.randint(2);
        uint32_t rmask = 0;
        for (int i = 0; i < num_r; ++i) rmask |= (1u << (conf[rng.randint((int)conf.size())] / M.n));
        for (int r = 0; r < M.m; ++r) {
            if ((rmask >> r) & 1u) {
                uint32_t bits = M.row[r];
                while (bits) { int c = __builtin_ctz(bits); bits &= bits - 1; M.set_zero(r, c); }
            }
        }
    } else {
        int num_c = 2 + rng.randint(2);
        uint32_t cmask = 0;
        for (int i = 0; i < num_c; ++i) cmask |= (1u << (conf[rng.randint((int)conf.size())] % M.n));
        for (int c = 0; c < M.n; ++c) {
            if ((cmask >> c) & 1u) {
                while (M.cdeg[c] > 0) M.set_zero(M.col_list[c][0], c);
            }
        }
    }
    while (M.ones < target) {
        int best = -1; int64_t best_sc = (1LL << 60);
        for (int r = 0; r < M.m; ++r) {
            uint32_t zm = (~M.row[r]) & ((1u << M.n) - 1u);
            while (zm) {
                int c = __builtin_ctz(zm); zm &= zm - 1;
                int64_t sc = M.delta_add_w(r, c) * 10000LL + (int64_t)(M.rdeg[r] + M.cdeg[c]) * 60LL + rng.randint(80);
                if (sc < best_sc) { best_sc = sc; best = r * M.n + c; }
            }
        }
        M.set_one(best / M.n, best % M.n);
    }
}

std::atomic<bool> g_found{false};
std::mutex g_mtx;
BitMatrix g_solution;

inline void report_if_solved_bit(const BitMatrix& M, int target) {
    if (M.viol == 0 && M.ones == target) {
        std::lock_guard<std::mutex> lk(g_mtx);
        if (!g_found.load() && M.recompute_viol() == 0 && M.ones == target) {
            g_solution = M;
            g_found.store(true);
        }
    }
}

inline void report_if_solved_w(const WeightedMatrix& M, int target) {
    if (M.viol == 0 && M.ones == target) {
        BitMatrix B = M.to_bitmatrix();
        report_if_solved_bit(B, target);
    }
}

// Exact depth-1 + depth-2 micro-polisher on BitMatrix when viol <= 3
bool exact_polish(BitMatrix& M, int target, std::vector<int>& conf) {
    if (M.viol == 0) { report_if_solved_bit(M, target); return true; }
    if (M.viol > 3) return false;
    M.collect_conflict_ones(conf);
    // Depth-1: remove 1 conflicting 1, add 1 zero with delta_add == 0
    for (int out_idx : conf) {
        int ro = out_idx / M.n, co = out_idx % M.n;
        int64_t dr = M.delta_remove(ro, co);
        if (M.viol + dr > 0) continue;
        M.set_zero_known(ro, co, dr);
        for (int ri = 0; ri < M.m; ++ri) {
            uint32_t zm = (~M.row[ri]) & ((1u << M.n) - 1u);
            while (zm) {
                int ci = __builtin_ctz(zm); zm &= zm - 1;
                if (ri == ro && ci == co) continue;
                if (M.delta_add(ri, ci) == 0) {
                    M.set_one_known(ri, ci, 0);
                    report_if_solved_bit(M, target);
                    return true;
                }
            }
        }
        M.set_one_known(ro, co, -dr);
    }
    // Depth-2 when viol == 2: try removing 2 conflicting 1s that clear both violations, then adding 2 zeros!
    if (M.viol == 2 && conf.size() <= 20) {
        for (size_t i = 0; i < conf.size(); ++i) {
            int r1 = conf[i] / M.n, c1 = conf[i] % M.n;
            int64_t dr1 = M.delta_remove(r1, c1);
            if (dr1 == 0) continue;
            M.set_zero_known(r1, c1, dr1);
            for (size_t j = i + 1; j < conf.size(); ++j) {
                int r2 = conf[j] / M.n, c2 = conf[j] % M.n;
                int64_t dr2 = M.delta_remove(r2, c2);
                if (M.viol + dr2 > 0) continue;
                M.set_zero_known(r2, c2, dr2);
                // Collect all 0-cells with delta_add == 0
                int z0[64], nz = 0;
                for (int ri = 0; ri < M.m && nz < 64; ++ri) {
                    uint32_t zm = (~M.row[ri]) & ((1u << M.n) - 1u);
                    while (zm && nz < 64) {
                        int ci = __builtin_ctz(zm); zm &= zm - 1;
                        if ((ri == r1 && ci == c1) || (ri == r2 && ci == c2)) continue;
                        if (M.delta_add(ri, ci) == 0) z0[nz++] = ri * M.n + ci;
                    }
                }
                for (int a = 0; a < nz; ++a) {
                    int ra = z0[a] / M.n, ca = z0[a] % M.n;
                    M.set_one_known(ra, ca, 0);
                    for (int b = a + 1; b < nz; ++b) {
                        int rb = z0[b] / M.n, cb = z0[b] % M.n;
                        if (M.delta_add(rb, cb) == 0) {
                            M.set_one_known(rb, cb, 0);
                            report_if_solved_bit(M, target);
                            return true;
                        }
                    }
                    M.set_zero_known(ra, ca, 0);
                }
                M.set_one_known(r2, c2, -dr2);
            }
            M.set_one_known(r1, c1, -dr1);
        }
    }
    return false;
}

// WORKER A: BREAKOUT DYNAMIC-WEIGHTING TABU + RUIN-AND-RECREATE
void worker_breakout(int tid, int m, int n, int target, double max_seconds,
                     const std::vector<BitMatrix>& seeds) {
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
    bool use_weights = (tid != 2);

    while (!g_found.load(std::memory_order_relaxed)) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= max_seconds) break;

        BitMatrix B;
        if (!seeds.empty() && (restart % 3 == 0)) {
            const BitMatrix& sd = seeds[(restart / 3 + tid) % seeds.size()];
            init_from_seed(B, sd, target, rng);
            if (restart >= 3) {
                int kicks = 10 + rng.randint(25);
                for (int k = 0; k < kicks; ++k) {
                    int r1 = rng.randint(m), c1 = rng.randint(n);
                    while (!B.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                    int r2 = rng.randint(m), c2 = rng.randint(n);
                    while (B.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                    B.set_zero(r1, c1); B.set_one(r2, c2);
                }
            }
        } else if (restart % 2 == 0) {
            init_biregular(B, m, n, target, rng);
        } else {
            init_balanced(B, m, n, target, rng);
        }
        restart++;
        if (B.viol == 0) { report_if_solved_bit(B, target); return; }

        WeightedMatrix M;
        M.from_bitmatrix(B);

        std::memset(tabu_out, 0, sizeof(tabu_out));
        std::memset(tabu_in, 0, sizeof(tabu_in));

        int base_tenure = 5 + tid * 3 + rng.randint(8);
        int64_t best_v = M.viol;
        int no_improve = 0;
        int plateau_cnt = 0;
        int max_no_improve = 22000 + tid * 10000;
        double deg_w = (tid == 0) ? 0.005 : ((tid == 1) ? 0.03 : 0.0);

        for (int iter = 1; iter <= 500000 && !g_found.load(std::memory_order_relaxed); ++iter) {
            if ((iter & 2047) == 0) {
                if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;
            }

            M.collect_conflict_ones(conflicts);
            if (conflicts.empty()) { report_if_solved_w(M, target); return; }

            for (int ri = 0; ri < m; ++ri) {
                uint32_t zmask = (~M.row[ri]) & ((1u << n) - 1u);
                while (zmask) {
                    int ci = __builtin_ctz(zmask); zmask &= zmask - 1;
                    base_add_v[ri][ci] = M.delta_add(ri, ci);
                    base_add_w[ri][ci] = use_weights ? M.delta_add_w(ri, ci) : base_add_v[ri][ci];
                }
            }

            int nconf = (int)conflicts.size();
            int sample_out = std::min(nconf, (M.viol <= 12) ? nconf : 16);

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
                        int ci = __builtin_ctz(zmask); zmask &= zmask - 1;
                        int in_idx = ri * n + ci;
                        if (in_idx == out_idx) continue;

                        bool affected = same_r || ((ro_cols_before >> ci) & 1u);
                        int64_t d_add_v = affected ? M.delta_add(ri, ci) : base_add_v[ri][ci];
                        int64_t new_v = M.viol + d_add_v;
                        if (new_v == 0) {
                            M.set_one(ri, ci);
                            report_if_solved_w(M, target);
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
                            best_score = sc; best_dw = dw; best_out = out_idx; best_in = in_idx;
                        }
                    }
                }
                M.set_one(ro, co);
            }

            if (best_out == -1) {
                best_out = conflicts[rng.randint(nconf)];
                int ri = rng.randint(m), ci = rng.randint(n);
                while (M.get(ri, ci)) { ri = rng.randint(m); ci = rng.randint(n); }
                best_in = ri * n + ci;
            }

            if (use_weights && best_dw >= 0) {
                if (++plateau_cnt >= 3) { M.bump_violating_weights(1, 96); plateau_cnt = 0; }
            } else {
                plateau_cnt = 0;
            }

            M.set_zero(best_out / n, best_out % n);
            M.set_one(best_in / n, best_in % n);

            int tenure = base_tenure + rng.randint(10);
            tabu_in[best_out] = iter + tenure;
            tabu_out[best_in] = iter + tenure;

            if (M.viol < best_v) {
                best_v = M.viol; no_improve = 0;
                if (best_v < global_min_v) global_min_v = best_v;
            } else {
                no_improve++;
            }

            if (no_improve >= max_no_improve) {
                if (best_v <= 6 && rng.randint(3) != 0) {
                    ruin_and_recreate_w(M, target, rng);
                    if (M.viol == 0) { report_if_solved_w(M, target); return; }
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

// WORKER B: BLAZING-FAST BITMASK PARALLEL TEMPERING SA + EXACT DEPTH-2 POLISH
void worker_pt_sa(int tid, int m, int n, int target, double max_seconds,
                  const std::vector<BitMatrix>& seeds, bool bireg_only) {
    FastRNG rng(0xfedcba9876543210ULL ^ ((uint64_t)(tid + 71) * 0xbf58476d1ce4e5b9ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    static constexpr int R = 6;
    double base_lo = (tid % 2 == 0) ? 0.11 : 0.17;
    double base_hi = (tid % 3 == 0) ? 1.70 : 2.50;
    double temps[R];
    for (int k = 0; k < R; ++k) temps[k] = base_lo * std::pow(base_hi / base_lo, (double)k / (R - 1));
    double deg_pen = bireg_only ? 0.0 : ((tid == 4) ? 0.015 : ((tid == 5) ? 0.05 : 0.0));

    BitMatrix reps[R];
    std::vector<int> polish_conf;
    polish_conf.reserve(64);
    for (int k = 0; k < R; ++k) {
        if (bireg_only) {
            init_biregular(reps[k], m, n, target, rng);
        } else if (!seeds.empty() && k < (int)seeds.size() && (k <= 1)) {
            init_from_seed(reps[k], seeds[(k + tid) % seeds.size()], target, rng);
        } else if (k % 2 == 0) {
            init_biregular(reps[k], m, n, target, rng);
        } else {
            init_balanced(reps[k], m, n, target, rng);
        }
        if (reps[k].viol == 0) { report_if_solved_bit(reps[k], target); return; }
    }

    int64_t min_v = (1LL << 60);
    int sweeps = 0;

    while (!g_found.load(std::memory_order_relaxed)) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;
        sweeps++;

        for (int k = 0; k < R; ++k) {
            BitMatrix& M = reps[k];
            double invT = 1.0 / temps[k];
            double dp = (k == 0) ? 0.0 : deg_pen;

            for (int step = 0; step < 4000; ++step) {
                if (M.viol == 0) { report_if_solved_bit(M, target); return; }
                int mt = bireg_only ? 0 : (step & 7);
                if (mt <= 1) {
                    // 25% degree-preserving 2x2 rectangle swap (100% if bireg_only)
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
                    if (M.viol == 0) { report_if_solved_bit(M, target); return; }
                    if (dv > 0 && rng.uniform() >= std::exp(-(double)dv * invT)) {
                        M.set_zero(r1, c2); M.set_zero(r2, c1);
                        M.set_one(r1, c1); M.set_one(r2, c2);
                    } else if (M.viol < min_v) {
                        min_v = M.viol;
                    }
                } else if (mt == 2) {
                    // 12.5% same-row shift (keeps row degrees balanced)
                    int r = rng.randint(m);
                    uint32_t om = M.row[r], zm = (~om) & ((1u << n) - 1u);
                    if (!om || !zm) continue;
                    int k1 = rng.randint(__builtin_popcount(om));
                    int k2 = rng.randint(__builtin_popcount(zm));
                    int c1 = 0, c2 = 0;
                    for (uint32_t t = om; ; t &= t - 1) { c1 = __builtin_ctz(t); if (k1-- == 0) break; }
                    for (uint32_t t = zm; ; t &= t - 1) { c2 = __builtin_ctz(t); if (k2-- == 0) break; }
                    int64_t dr = M.delta_remove(r, c1);
                    int64_t dsq0 = M.deg_sq;
                    M.set_zero_known(r, c1, dr);
                    int64_t da = M.delta_add(r, c2);
                    if (M.viol + da == 0) { M.set_one_known(r, c2, da); report_if_solved_bit(M, target); return; }
                    int64_t ddsq = (2 * M.rdeg[r] + 1 + 2 * M.cdeg[c2] + 1) + (M.deg_sq - dsq0);
                    double dE = (double)(dr + da) + dp * (double)ddsq;
                    if (dE <= 0.0 || rng.uniform() < std::exp(-dE * invT)) {
                        M.set_one_known(r, c2, da);
                        if (M.viol < min_v) min_v = M.viol;
                    } else {
                        M.set_one_known(r, c1, -dr);
                    }
                } else {
                    // 62.5% conflict-biased 1<->0 swap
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
                    int64_t dsq0 = M.deg_sq;
                    M.set_zero_known(r1, c1, dr);
                    int64_t da = M.delta_add(r2, c2);
                    if (M.viol + da == 0) { M.set_one_known(r2, c2, da); report_if_solved_bit(M, target); return; }
                    int64_t ddsq = (2 * M.rdeg[r2] + 1 + 2 * M.cdeg[c2] + 1) + (M.deg_sq - dsq0);
                    double dE = (double)(dr + da) + dp * (double)ddsq;
                    if (dE <= 0.0 || rng.uniform() < std::exp(-dE * invT)) {
                        M.set_one_known(r2, c2, da);
                        if (M.viol < min_v) min_v = M.viol;
                    } else {
                        M.set_one_known(r1, c1, -dr);
                    }
                }
            }
        }

        // Exact depth-1 & depth-2 micro-polisher on coldest replicas
        if (reps[0].viol > 0 && reps[0].viol <= 3) {
            if (exact_polish(reps[0], target, polish_conf)) return;
        }
        if (reps[1].viol > 0 && reps[1].viol <= 2) {
            if (exact_polish(reps[1], target, polish_conf)) return;
        }

        // Replica exchange
        for (int k = (sweeps & 1); k + 1 < R; k += 2) {
            double dE = (double)(reps[k].viol - reps[k + 1].viol);
            double dBeta = (1.0 / temps[k]) - (1.0 / temps[k + 1]);
            double arg = dE * dBeta;
            if (arg >= 0.0 || rng.uniform() < std::exp(arg)) std::swap(reps[k], reps[k + 1]);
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
    BitMatrix B;
    init_biregular(B, 16, 23, 164, rng);
    WeightedMatrix W;
    W.from_bitmatrix(B);
    if (B.ones != 164 || B.viol != B.recompute_viol() || W.viol != B.viol) {
        std::cerr << "SELF TEST 1 FAILED\n"; std::exit(1);
    }
    for (int i = 0; i < 1000; ++i) {
        if ((i & 127) == 0) W.bump_violating_weights(1, 64);
        int r1 = rng.randint(16), c1 = rng.randint(23);
        while (!B.get(r1, c1)) { r1 = rng.randint(16); c1 = rng.randint(23); }
        int r2 = rng.randint(16), c2 = rng.randint(23);
        while (B.get(r2, c2)) { r2 = rng.randint(16); c2 = rng.randint(23); }
        B.set_zero(r1, c1); B.set_one(r2, c2);
        W.set_zero(r1, c1); W.set_one(r2, c2);
        if (B.viol != W.viol) { std::cerr << "SELF TEST SYNC FAILED\n"; std::exit(1); }
    }
    if (B.viol != B.recompute_viol()) { std::cerr << "SELF TEST EXACT FAILED\n"; std::exit(1); }
}

int main(int argc, char** argv) {
    self_test();
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " m n target_ones seconds [out_file] [seed1] [seed2] ...\n";
        return 1;
    }
    int m = std::atoi(argv[1]);
    int n = std::atoi(argv[2]);
    int target = std::atoi(argv[3]);
    double max_seconds = std::atof(argv[4]);
    std::string out_file = (argc >= 6) ? argv[5] : "";

    if (m > MAXM || n > MAXN) {
        std::cerr << "Dimensions exceed MAXM=" << MAXM << " MAXN=" << MAXN << "\n";
        return 1;
    }
    init_tables(m);

    std::vector<BitMatrix> seeds;
    for (int i = 6; i < argc; ++i) {
        BitMatrix sm;
        if (sm.load_from_file(argv[i], m, n)) seeds.push_back(sm);
    }

    int nthreads = (int)std::thread::hardware_concurrency();
    if (nthreads < 2) nthreads = 4;

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::thread> threads;
    for (int t = 0; t < nthreads; ++t) {
        if (t < 3) {
            threads.emplace_back(worker_breakout, t, m, n, target, max_seconds, std::cref(seeds));
        } else if (t == nthreads - 1) {
            threads.emplace_back(worker_pt_sa, t, m, n, target, max_seconds, std::cref(seeds), true);
        } else {
            threads.emplace_back(worker_pt_sa, t, m, n, target, max_seconds, std::cref(seeds), false);
        }
    }
    for (auto& th : threads) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (g_found.load()) {
        int64_t check = g_solution.recompute_viol();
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
