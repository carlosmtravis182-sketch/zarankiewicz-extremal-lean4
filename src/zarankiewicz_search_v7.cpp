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
#include <unordered_set>
#include <vector>

static constexpr int MAXM = 18;
static constexpr int MAXN = 32;
static constexpr int MAXT = 816; // C(18, 3)

static uint16_t g_tid[MAXM][MAXM][MAXM];
static uint16_t g_t_r1[MAXT], g_t_r2[MAXT], g_t_r3[MAXT];
static int g_num_triples = 0;
static int g_triples_m = -1;
static int32_t ADD_COST[MAXN + 2], REM_COST[MAXN + 2], C3_LUT[MAXN + 2];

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
    for (int a = 0; a < m; ++a)
        for (int b = a + 1; b < m; ++b)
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

    inline uint64_t hash64() const {
        uint64_t h = 0x9e3779b97f4a7c15ULL;
        for (int r = 0; r < m; ++r) {
            h ^= (uint64_t)row[r] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }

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

    inline void set_one_known(int r, int c, int64_t dv) {
        viol += dv; row[r] |= (1u << c); col[c] |= (1u << r);
        deg_sq += 2 * rdeg[r] + 1 + 2 * cdeg[c] + 1;
        rdeg[r]++; cdeg[c]++; ones++;
    }

    inline void set_zero_known(int r, int c, int64_t dv) {
        viol += dv; row[r] &= ~(1u << c); col[c] &= ~(1u << r);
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

    int64_t recompute_deg_sq() const {
        int64_t ds = 0;
        for (int r = 0; r < m; ++r) { int d = __builtin_popcount(row[r]); ds += d * d; }
        for (int c = 0; c < n; ++c) { int d = __builtin_popcount(col[c]); ds += d * d; }
        return ds;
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
        std::string s; s.reserve(m * (n + 1));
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
        int src_m = (int)lines.size(), src_n = (int)lines[0].size();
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
            for (int r : ro) for (int c = 0; c < src_n; ++c) if (lines[r][c] == '1') cd[c]++;
            std::sort(co.begin(), co.end(), [&](int a, int b) { return cd[a] > cd[b]; });
            co.resize(target_n);
        }
        for (int r = 0; r < (int)ro.size(); ++r)
            for (int c = 0; c < (int)co.size(); ++c)
                if (lines[ro[r]][co[c]] == '1') set_one(r, c);
        return true;
    }
};

// Weighted state for Dynamic Triple-Weighting Breakout Local Search (L1-cached!)
struct WeightedMatrix {
    BitMatrix M;
    uint8_t tcnt[MAXT]{};
    uint32_t tw[MAXT]{};
    int64_t wviol = 0;

    void sync_from(const BitMatrix& src) {
        M = src;
        std::memset(tcnt, 0, sizeof(tcnt));
        wviol = 0;
        for (int t = 0; t < g_num_triples; ++t) {
            if (tw[t] == 0) tw[t] = 1;
            int k = __builtin_popcount(M.row[g_t_r1[t]] & M.row[g_t_r2[t]] & M.row[g_t_r3[t]]);
            tcnt[t] = (uint8_t)k;
            if (k >= 3) wviol += (int64_t)tw[t] * C3_LUT[k];
        }
    }

    void reset_weights() {
        for (int t = 0; t < g_num_triples; ++t) tw[t] = 1;
        sync_from(M);
    }

    inline void delta_add_both(int r, int c, int64_t& dv, int64_t& dw) const {
        uint32_t mask = M.col[c] & ~(1u << r);
        dv = 0; dw = 0;
        while (mask) {
            int r1 = __builtin_ctz(mask); mask &= mask - 1;
            uint32_t mask2 = mask;
            while (mask2) {
                int r2 = __builtin_ctz(mask2); mask2 &= mask2 - 1;
                uint16_t tid = g_tid[r][r1][r2];
                int k = tcnt[tid];
                if (k >= 2) {
                    int32_t dc = ADD_COST[k];
                    dv += dc;
                    dw += (int64_t)tw[tid] * dc;
                }
            }
        }
    }

    inline void delta_rem_both(int r, int c, int64_t& dv, int64_t& dw) const {
        uint32_t mask = M.col[c] & ~(1u << r);
        dv = 0; dw = 0;
        while (mask) {
            int r1 = __builtin_ctz(mask); mask &= mask - 1;
            uint32_t mask2 = mask;
            while (mask2) {
                int r2 = __builtin_ctz(mask2); mask2 &= mask2 - 1;
                uint16_t tid = g_tid[r][r1][r2];
                int k = tcnt[tid];
                if (k >= 3) {
                    int32_t dc = REM_COST[k];
                    dv -= dc;
                    dw -= (int64_t)tw[tid] * dc;
                }
            }
        }
    }

    inline void set_one_w(int r, int c) {
        uint32_t mask = M.col[c] & ~(1u << r);
        int64_t dv = 0;
        while (mask) {
            int r1 = __builtin_ctz(mask); mask &= mask - 1;
            uint32_t mask2 = mask;
            while (mask2) {
                int r2 = __builtin_ctz(mask2); mask2 &= mask2 - 1;
                uint16_t tid = g_tid[r][r1][r2];
                int k = tcnt[tid]++;
                if (k >= 2) {
                    int32_t dc = ADD_COST[k];
                    dv += dc;
                    wviol += (int64_t)tw[tid] * dc;
                }
            }
        }
        M.set_one_known(r, c, dv);
    }

    inline void set_zero_w(int r, int c) {
        uint32_t mask = M.col[c] & ~(1u << r);
        int64_t dv = 0;
        while (mask) {
            int r1 = __builtin_ctz(mask); mask &= mask - 1;
            uint32_t mask2 = mask;
            while (mask2) {
                int r2 = __builtin_ctz(mask2); mask2 &= mask2 - 1;
                uint16_t tid = g_tid[r][r1][r2];
                int k = tcnt[tid]--;
                if (k >= 3) {
                    int32_t dc = REM_COST[k];
                    dv -= dc;
                    wviol -= (int64_t)tw[tid] * dc;
                }
            }
        }
        M.set_zero_known(r, c, dv);
    }

    void bump_violated_weights() {
        uint32_t maxw = 0;
        for (int t = 0; t < g_num_triples; ++t) {
            if (tcnt[t] >= 3) {
                tw[t]++;
                wviol += C3_LUT[tcnt[t]];
                if (tw[t] > maxw) maxw = tw[t];
            }
        }
        if (maxw >= 64) {
            wviol = 0;
            for (int t = 0; t < g_num_triples; ++t) {
                tw[t] = (tw[t] + 1) >> 1;
                if (tcnt[t] >= 3) wviol += (int64_t)tw[t] * C3_LUT[tcnt[t]];
            }
        }
    }
};

// Initializers (100% UB-free!)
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
    std::vector<int> cols(n); std::iota(cols.begin(), cols.end(), 0);
    for (int r = 0; r < m; ++r) {
        for (int i = n - 1; i > 0; --i) std::swap(cols[i], cols[rng.randint(i + 1)]);
        std::stable_sort(cols.begin(), cols.end(), [&](int a, int b) { return cd[a] > cd[b]; });
        for (int k = 0; k < rd[r]; ++k) { M.set_one(r, cols[k]); cd[cols[k]]--; }
    }
    for (int s = 0; s < m * n * 10; ++s) {
        int r1 = rng.randint(m), r2 = rng.randint(m);
        if (r1 == r2) continue;
        uint32_t d1 = M.row[r1] & ~M.row[r2], d2 = M.row[r2] & ~M.row[r1];
        if (!d1 || !d2) continue;
        int k1 = rng.randint(__builtin_popcount(d1)), k2 = rng.randint(__builtin_popcount(d2));
        int c1 = 0, c2 = 0;
        for (uint32_t t = d1; ; t &= t - 1) { c1 = __builtin_ctz(t); if (k1-- == 0) break; }
        for (uint32_t t = d2; ; t &= t - 1) { c2 = __builtin_ctz(t); if (k2-- == 0) break; }
        M.set_zero(r1, c1); M.set_zero(r2, c2); M.set_one(r1, c2); M.set_one(r2, c1);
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

// Global coordination
std::atomic<bool> g_found{false};
std::atomic<int64_t> g_global_min_viol{1000000000LL};
std::mutex g_mtx;
BitMatrix g_solution;

// Two-tier non-starving ring-buffer elite pool: V1 never overwritten by V2!
std::mutex g_pool_mtx;
std::vector<BitMatrix> g_v1_pool;
std::vector<BitMatrix> g_v2_pool;
std::unordered_set<uint64_t> g_v1_hashes;
std::unordered_set<uint64_t> g_v2_hashes;
size_t g_v1_write = 0, g_v2_write = 0;
std::atomic<uint64_t> g_v1_total{0}, g_v2_total{0};

inline void update_min_viol(int64_t v) {
    int64_t cur = g_global_min_viol.load(std::memory_order_relaxed);
    while (v < cur && !g_global_min_viol.compare_exchange_weak(cur, v, std::memory_order_relaxed)) {}
}

inline void report_if_solved(const BitMatrix& M, int target) {
    if (M.viol == 0 && M.ones == target) {
        std::lock_guard<std::mutex> lk(g_mtx);
        if (!g_found.load() && M.recompute_viol() == 0 && M.ones == target) {
            g_solution = M;
            g_global_min_viol.store(0);
            g_found.store(true);
        }
    }
}

inline void submit_elite(const BitMatrix& M) {
    update_min_viol(M.viol);
    if (M.viol <= 0 || M.viol > 2) return;
    uint64_t h = M.hash64();
    std::lock_guard<std::mutex> lk(g_pool_mtx);
    if (M.viol == 1) {
        if (g_v1_hashes.size() >= 16384) g_v1_hashes.clear();
        if (g_v1_hashes.insert(h).second) {
            g_v1_total.fetch_add(1, std::memory_order_relaxed);
            if (g_v1_pool.size() < 512) g_v1_pool.push_back(M);
            else { g_v1_pool[g_v1_write] = M; g_v1_write = (g_v1_write + 1) & 511; }
        }
    } else {
        if (g_v2_hashes.size() >= 8192) g_v2_hashes.clear();
        if (g_v2_hashes.insert(h).second) {
            g_v2_total.fetch_add(1, std::memory_order_relaxed);
            if (g_v2_pool.size() < 256) g_v2_pool.push_back(M);
            else { g_v2_pool[g_v2_write] = M; g_v2_write = (g_v2_write + 1) & 255; }
        }
    }
}

// =========================================================================
// EXACT 2-OUT, 2-IN REPAIR FROM A viol == 1 STATE (< 1ms!)
// Remove 1 of the 9 conflicting cells (now viol == 0, ones == target - 1).
// Then try EVERY other 1-cell (rb, cb): remove it and find all 0-cells
// with delta_add == 0 (using incremental affected-cell cache). If >= 2 exist,
// check if ANY pair can be added simultaneously with viol == 0!
// =========================================================================
bool repair_2opt_from_v1(BitMatrix M, int target) {
    if (M.viol == 0) { report_if_solved(M, target); return true; }
    if (M.viol != 1) return false;

    std::vector<int> conf;
    conf.reserve(16);
    M.collect_conflict_ones(conf);

    int64_t base_add[MAXM][MAXN];
    int zero_cands[MAXM * MAXN];

    for (int c_idx : conf) {
        if (g_found.load(std::memory_order_relaxed)) return true;
        int ro = c_idx / M.n, co = c_idx % M.n;
        int64_t dr1 = M.delta_remove(ro, co);
        if (M.viol + dr1 != 0) continue;
        M.set_zero_known(ro, co, dr1);

        // First check 1-out, 1-in (fast path) and build base_add for the valid (target-1) state
        for (int ri = 0; ri < M.m; ++ri) {
            uint32_t zm = (~M.row[ri]) & ((1u << M.n) - 1u);
            while (zm) {
                int ci = __builtin_ctz(zm); zm &= zm - 1;
                int64_t da = M.delta_add(ri, ci);
                base_add[ri][ci] = da;
                if (da == 0 && !(ri == ro && ci == co)) {
                    M.set_one_known(ri, ci, 0);
                    report_if_solved(M, target);
                    return true;
                }
            }
        }

        // Now try removing ANY second 1-cell (rb, cb)!
        for (int rb = 0; rb < M.m; ++rb) {
            uint32_t ob = M.row[rb];
            while (ob) {
                int cb = __builtin_ctz(ob); ob &= ob - 1;
                uint32_t rb_before = M.row[rb];
                M.set_zero_known(rb, cb, 0); // viol was 0, so delta_remove is guaranteed 0!

                int nz = 0;
                for (int ri = 0; ri < M.m; ++ri) {
                    uint32_t zm = (~M.row[ri]) & ((1u << M.n) - 1u);
                    bool sr = (ri == rb);
                    while (zm) {
                        int ci = __builtin_ctz(zm); zm &= zm - 1;
                        if (ri == rb && ci == cb) continue;
                        if (ri == ro && ci == co) continue;
                        bool aff = sr || ((rb_before >> ci) & 1u);
                        int64_t da = aff ? M.delta_add(ri, ci) : base_add[ri][ci];
                        if (da == 0) zero_cands[nz++] = ri * M.n + ci;
                    }
                }
                if (nz >= 2) {
                    for (int i = 0; i < nz; ++i) {
                        int r1 = zero_cands[i] / M.n, c1 = zero_cands[i] % M.n;
                        M.set_one_known(r1, c1, 0);
                        for (int j = i + 1; j < nz; ++j) {
                            int r2 = zero_cands[j] / M.n, c2 = zero_cands[j] % M.n;
                            if (M.delta_add(r2, c2) == 0) {
                                M.set_one_known(r2, c2, 0);
                                report_if_solved(M, target);
                                return true;
                            }
                        }
                        M.set_zero_known(r1, c1, 0);
                    }
                }
                M.set_one_known(rb, cb, 0);
            }
        }
        M.set_one_known(ro, co, -dr1);
    }
    return false;
}

// =========================================================================
// DEEP EJECTION-CHAIN BFS + INLINE 2-OPT REPAIR ON THE viol == 1 MANIFOLD
// =========================================================================
bool ejection_chain_bfs(BitMatrix start, int target, int max_nodes, int max_2opt_checks, FastRNG& rng) {
    if (start.viol == 0) { report_if_solved(start, target); return true; }
    if (start.viol > 2) return false;
    if (start.viol == 1 && max_2opt_checks > 0) {
        if (repair_2opt_from_v1(start, target)) return true;
        max_2opt_checks--;
    }

    std::vector<BitMatrix> frontier;
    frontier.reserve(max_nodes + 16);
    std::unordered_set<uint64_t> visited;
    visited.reserve(max_nodes * 2);

    frontier.push_back(start);
    visited.insert(start.hash64());

    std::vector<int> conf;
    conf.reserve(32);

    for (size_t qi = 0; qi < frontier.size() && (int)frontier.size() < max_nodes && !g_found.load(std::memory_order_relaxed); ++qi) {
        BitMatrix cur = frontier[qi];
        if (qi > 0 && cur.viol == 1 && max_2opt_checks > 0) {
            if (repair_2opt_from_v1(cur, target)) return true;
            max_2opt_checks--;
        }
        cur.collect_conflict_ones(conf);
        for (int i = (int)conf.size() - 1; i > 0; --i) std::swap(conf[i], conf[rng.randint(i + 1)]);

        for (int out_idx : conf) {
            int ro = out_idx / cur.n, co = out_idx % cur.n;
            int64_t dr = cur.delta_remove(ro, co);
            if (cur.viol + dr > 1) continue;
            cur.set_zero_known(ro, co, dr);
            int64_t v_after_rem = cur.viol;

            for (int ri = 0; ri < cur.m; ++ri) {
                uint32_t zm = (~cur.row[ri]) & ((1u << cur.n) - 1u);
                while (zm) {
                    int ci = __builtin_ctz(zm); zm &= zm - 1;
                    if (ri == ro && ci == co) continue;
                    int64_t da = cur.delta_add(ri, ci);
                    if (v_after_rem + da == 0) {
                        cur.set_one_known(ri, ci, da);
                        report_if_solved(cur, target);
                        return true;
                    }
                    if (v_after_rem + da == 1 && (int)frontier.size() < max_nodes) {
                        cur.set_one_known(ri, ci, da);
                        uint64_t h = cur.hash64();
                        if (visited.insert(h).second) frontier.push_back(cur);
                        cur.set_zero_known(ri, ci, -da);
                    }
                }
            }
            cur.set_one_known(ro, co, -dr);
        }
    }
    return false;
}

// =========================================================================
// WORKER A: ELITE 2-OPT + DEEP EJECTION-CHAIN POLISHER (Cores 0..1)
// =========================================================================
void worker_elite_polisher(int tid, int m, int n, int target, double max_seconds,
                           const std::vector<BitMatrix>& seeds) {
    FastRNG rng(0x7777777712345678ULL ^ ((uint64_t)(tid + 13) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();
    size_t c1 = 0, c2 = 0;
    int polished_v1 = 0, polished_v2 = 0;

    while (!g_found.load(std::memory_order_relaxed)) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;

        BitMatrix M;
        int got_tier = 0;
        {
            std::lock_guard<std::mutex> lk(g_pool_mtx);
            if (!g_v1_pool.empty() && (c1 < g_v1_pool.size() || rng.randint(4) != 0)) {
                M = g_v1_pool[c1 % g_v1_pool.size()];
                c1++;
                got_tier = 1;
            } else if (!g_v2_pool.empty()) {
                M = g_v2_pool[c2 % g_v2_pool.size()];
                c2++;
                got_tier = 2;
            }
        }

        if (got_tier == 1) {
            polished_v1++;
            if (ejection_chain_bfs(M, target, 900, 18, rng)) return;
        } else if (got_tier == 2) {
            polished_v2++;
            if (ejection_chain_bfs(M, target, 350, 8, rng)) return;
        } else {
            // Pool empty: seed a quick init and kick into Breakout Tabu below
            if (!seeds.empty() && rng.randint(2) == 0) init_from_seed(M, seeds[rng.randint((int)seeds.size())], target, rng);
            else init_biregular(M, m, n, target, rng);
            if (M.viol == 0) { report_if_solved(M, target); return; }
            submit_elite(M);
            std::this_thread::sleep_for(std::chrono::milliseconds(5));
        }
    }
    if (tid == 0 && !g_found.load()) {
        std::cerr << "  [v7-polish t0 p_v1=" << polished_v1 << " p_v2=" << polished_v2
                  << " tot_v1=" << g_v1_total.load() << " tot_v2=" << g_v2_total.load() << "]\n";
    }
}

// =========================================================================
// WORKER B: DYNAMIC TRIPLE-WEIGHTING BREAKOUT TABU + RUIN&RECREATE (Cores 2..3)
// =========================================================================
void worker_breakout_tabu(int tid, int m, int n, int target, double max_seconds,
                          const std::vector<BitMatrix>& seeds) {
    FastRNG rng(0x3141592653589793ULL ^ ((uint64_t)(tid + 37) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    WeightedMatrix W;
    std::vector<int> conf;
    conf.reserve(m * n);
    int tabu_out[MAXM * MAXN], tabu_in[MAXM * MAXN];
    int64_t base_v[MAXM][MAXN], base_w[MAXM][MAXN];

    int restarts = 0;
    while (!g_found.load(std::memory_order_relaxed)) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;
        restarts++;

        BitMatrix initM;
        if (!seeds.empty() && (restarts % 3 != 0)) {
            init_from_seed(initM, seeds[rng.randint((int)seeds.size())], target, rng);
            int kicks = 4 + rng.randint(16);
            for (int k = 0; k < kicks; ++k) {
                int r1 = rng.randint(m), c1 = rng.randint(n);
                while (!initM.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                int r2 = rng.randint(m), c2 = rng.randint(n);
                while (initM.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                initM.set_zero(r1, c1); initM.set_one(r2, c2);
            }
        } else if (restarts % 2 == 0) {
            init_biregular(initM, m, n, target, rng);
        } else {
            init_balanced(initM, m, n, target, rng);
        }
        if (initM.viol == 0) { report_if_solved(initM, target); return; }

        W.M = initM;
        W.reset_weights();
        std::memset(tabu_out, 0, sizeof(tabu_out));
        std::memset(tabu_in, 0, sizeof(tabu_in));

        int64_t best_v = W.M.viol;
        int stag = 0;
        int tenure_base = 5 + rng.randint(9);

        for (int iter = 1; iter <= 5000 && !g_found.load(std::memory_order_relaxed); ++iter) {
            if ((iter & 255) == 0) {
                if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;
            }
            if (W.M.viol <= 2) {
                submit_elite(W.M);
                if (W.M.viol == 1 && (iter & 7) == 0) {
                    if (repair_2opt_from_v1(W.M, target)) return;
                }
            }

            W.M.collect_conflict_ones(conf);
            if (conf.empty()) { report_if_solved(W.M, target); return; }

            for (int ri = 0; ri < m; ++ri) {
                uint32_t zm = (~W.M.row[ri]) & ((1u << n) - 1u);
                while (zm) {
                    int ci = __builtin_ctz(zm); zm &= zm - 1;
                    W.delta_add_both(ri, ci, base_v[ri][ci], base_w[ri][ci]);
                }
            }

            int nconf = (int)conf.size();
            int sample_out = std::min(nconf, (W.M.viol <= 12) ? nconf : 16);
            int best_out = -1, best_in = -1;
            double best_sc = 1e18;

            for (int s = 0; s < sample_out; ++s) {
                int out_idx = (sample_out == nconf) ? conf[s] : conf[rng.randint(nconf)];
                int ro = out_idx / n, co = out_idx % n;
                bool is_to = (iter < tabu_out[out_idx]);
                int64_t drv, drw;
                W.delta_rem_both(ro, co, drv, drw);
                uint32_t ro_before = W.M.row[ro];
                W.set_zero_w(ro, co);

                for (int ri = 0; ri < m; ++ri) {
                    uint32_t zm = (~W.M.row[ri]) & ((1u << n) - 1u);
                    bool sr = (ri == ro);
                    while (zm) {
                        int ci = __builtin_ctz(zm); zm &= zm - 1;
                        int in_idx = ri * n + ci;
                        if (in_idx == out_idx) continue;
                        bool aff = sr || ((ro_before >> ci) & 1u);
                        int64_t dav, daw;
                        if (aff) W.delta_add_both(ri, ci, dav, daw);
                        else { dav = base_v[ri][ci]; daw = base_w[ri][ci]; }
                        int64_t nv = W.M.viol + dav;
                        if (nv == 0) {
                            W.set_one_w(ri, ci);
                            report_if_solved(W.M, target);
                            return;
                        }
                        if ((is_to || iter < tabu_in[in_idx]) && nv >= best_v) continue;
                        double sc = (double)(drw + daw) + 0.01 * (double)(drv + dav) + rng.uniform() * 1e-3;
                        if (sc < best_sc) { best_sc = sc; best_out = out_idx; best_in = in_idx; }
                    }
                }
                W.set_one_w(ro, co);
            }
            if (best_out == -1) break;
            W.set_zero_w(best_out / n, best_out % n);
            W.set_one_w(best_in / n, best_in % n);
            int ten = tenure_base + rng.randint(8);
            tabu_in[best_out] = iter + ten;
            tabu_out[best_in] = iter + ten;

            if (W.M.viol < best_v) {
                best_v = W.M.viol;
                stag = 0;
                update_min_viol(best_v);
                if (best_v <= 2) submit_elite(W.M);
            } else {
                stag++;
                if (stag >= 25 && (stag % 15 == 0)) {
                    W.bump_violated_weights();
                }
                if (stag >= 220) {
                    // Ruin-and-recreate perturbation (remove 4..7 cells near conflicts, greedy add back)
                    int rr_k = 4 + rng.randint(4);
                    for (int k = 0; k < rr_k; ++k) {
                        int r1 = rng.randint(m), c1 = rng.randint(n);
                        while (!W.M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                        W.set_zero_w(r1, c1);
                    }
                    for (int k = 0; k < rr_k; ++k) {
                        int br = -1, bc = -1; int64_t bsc = (1LL << 60);
                        for (int ri = 0; ri < m; ++ri) {
                            uint32_t zm = (~W.M.row[ri]) & ((1u << n) - 1u);
                            while (zm) {
                                int ci = __builtin_ctz(zm); zm &= zm - 1;
                                int64_t dv, dw;
                                W.delta_add_both(ri, ci, dv, dw);
                                int64_t sc = dv * 1000LL + rng.randint(250);
                                if (sc < bsc) { bsc = sc; br = ri; bc = ci; }
                            }
                        }
                        W.set_one_w(br, bc);
                    }
                    stag = 0;
                }
            }
        }
    }
}

// =========================================================================
// WORKER C: CLEAN DETAILED-BALANCE BITMASK PARALLEL TEMPERING SA (Cores 4..7)
// =========================================================================
void worker_pt_sa(int tid, int m, int n, int target, double max_seconds,
                  const std::vector<BitMatrix>& seeds) {
    FastRNG rng(0xfedcba9876543210ULL ^ ((uint64_t)(tid + 71) * 0xbf58476d1ce4e5b9ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    static constexpr int R = 6;
    double base_lo = (tid % 2 == 0) ? 0.09 : 0.15;
    double base_hi = (tid % 2 == 0) ? 2.00 : 2.80;
    double temps[R];
    for (int k = 0; k < R; ++k) temps[k] = base_lo * std::pow(base_hi / base_lo, (double)k / (R - 1));
    double deg_pen = (tid == 6) ? 0.012 : ((tid == 7) ? 0.04 : 0.0);

    BitMatrix reps[R];
    for (int k = 0; k < R; ++k) {
        if (!seeds.empty() && k < 2 && (tid % 2 == 0)) {
            init_from_seed(reps[k], seeds[(k + tid) % seeds.size()], target, rng);
        } else if (k % 2 == 0) {
            init_biregular(reps[k], m, n, target, rng);
        } else {
            init_balanced(reps[k], m, n, target, rng);
        }
        if (reps[k].viol == 0) { report_if_solved(reps[k], target); return; }
        update_min_viol(reps[k].viol);
    }

    int sweeps = 0;
    while (!g_found.load(std::memory_order_relaxed)) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;
        sweeps++;

        for (int k = 0; k < R; ++k) {
            BitMatrix& M = reps[k];
            double invT = 1.0 / temps[k];
            double dp = (k == 0) ? 0.0 : deg_pen;

            for (int step = 0; step < 3500; ++step) {
                if (M.viol == 0) { report_if_solved(M, target); return; }
                if ((step & 3) == 0) {
                    // 25% degree-preserving 2x2 switch (preserves deg_sq exactly!)
                    int r1 = rng.randint(m), r2 = rng.randint(m);
                    if (r1 == r2) continue;
                    uint32_t d1 = M.row[r1] & ~M.row[r2], d2 = M.row[r2] & ~M.row[r1];
                    if (!d1 || !d2) continue;
                    int k1 = rng.randint(__builtin_popcount(d1)), k2 = rng.randint(__builtin_popcount(d2));
                    int c1 = 0, c2 = 0;
                    for (uint32_t t = d1; ; t &= t - 1) { c1 = __builtin_ctz(t); if (k1-- == 0) break; }
                    for (uint32_t t = d2; ; t &= t - 1) { c2 = __builtin_ctz(t); if (k2-- == 0) break; }
                    int64_t vold = M.viol;
                    M.set_zero(r1, c1); M.set_zero(r2, c2); M.set_one(r1, c2); M.set_one(r2, c1);
                    int64_t dv = M.viol - vold;
                    if (M.viol == 0) { report_if_solved(M, target); return; }
                    if (dv > 0 && rng.uniform() >= std::exp(-(double)dv * invT)) {
                        M.set_zero(r1, c2); M.set_zero(r2, c1); M.set_one(r1, c1); M.set_one(r2, c2);
                    } else if (M.viol <= 2) {
                        submit_elite(M);
                    }
                } else {
                    // Uniform 1-cell <-> 0-cell swap (exact Metropolis detailed balance!)
                    int r1 = rng.randint(m), c1 = rng.randint(n);
                    while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                    int r2 = rng.randint(m), c2 = rng.randint(n);
                    while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                    int64_t dr = M.delta_remove(r1, c1);
                    int64_t dsq0 = M.deg_sq;
                    M.set_zero_known(r1, c1, dr);
                    int64_t da = M.delta_add(r2, c2);
                    if (M.viol + da == 0) { M.set_one_known(r2, c2, da); report_if_solved(M, target); return; }
                    int64_t ddsq = (2 * M.rdeg[r2] + 1 + 2 * M.cdeg[c2] + 1) + (M.deg_sq - dsq0);
                    double dE = (double)(dr + da) + dp * (double)ddsq;
                    if (dE <= 0.0 || rng.uniform() < std::exp(-dE * invT)) {
                        M.set_one_known(r2, c2, da);
                        if (M.viol <= 2) submit_elite(M);
                    } else {
                        M.set_one_known(r1, c1, -dr);
                    }
                }
            }
        }

        // Coldest replica instant 2-opt check on viol == 1!
        if (reps[0].viol <= 2) {
            submit_elite(reps[0]);
            if (reps[0].viol == 1 && (sweeps & 7) == 0) {
                if (repair_2opt_from_v1(reps[0], target)) return;
            }
        }

        // Exact Hamiltonian replica exchange
        for (int k = (sweeps & 1); k + 1 < R; k += 2) {
            double dpA = (k == 0) ? 0.0 : deg_pen;
            double dpB = deg_pen;
            double eA = (double)reps[k].viol + dpA * (double)reps[k].deg_sq;
            double eB = (double)reps[k + 1].viol + dpB * (double)reps[k + 1].deg_sq;
            double eA_at_B = (double)reps[k].viol + dpB * (double)reps[k].deg_sq;
            double eB_at_A = (double)reps[k + 1].viol + dpA * (double)reps[k + 1].deg_sq;
            double arg = (eA - eB_at_A) / temps[k] + (eB - eA_at_B) / temps[k + 1];
            if (arg >= 0.0 || rng.uniform() < std::exp(arg)) std::swap(reps[k], reps[k + 1]);
        }

        if ((sweeps & 127) == 0) {
            if (rng.randint(2) == 0) init_biregular(reps[R - 1], m, n, target, rng);
            else init_balanced(reps[R - 1], m, n, target, rng);
        }
    }
}

// =========================================================================
// BUILT-IN SELF-TEST: Verify ALL incremental evaluators & affected-cell cache!
// =========================================================================
int run_self_test() {
    int m = 13, n = 19, target = 122;
    init_tables(m);
    FastRNG rng(0x1337c0deULL);
    BitMatrix M;
    init_biregular(M, m, n, target, rng);
    WeightedMatrix W;
    W.M = M;
    W.reset_weights();
    for (int t = 0; t < g_num_triples; ++t) W.tw[t] = 1 + rng.randint(7);
    W.sync_from(M);

    for (int step = 0; step < 2000; ++step) {
        int r1 = rng.randint(m), c1 = rng.randint(n);
        while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
        int r2 = rng.randint(m), c2 = rng.randint(n);
        while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }

        // Test affected-cell cache invariance before move (every 100 steps)
        if ((step % 100) == 0) {
            int64_t base_a[MAXM][MAXN];
            for (int ri = 0; ri < m; ++ri)
                for (int ci = 0; ci < n; ++ci)
                    if (!M.get(ri, ci)) base_a[ri][ci] = M.delta_add(ri, ci);
            uint32_t r1_before = M.row[r1];
            int64_t dr = M.delta_remove(r1, c1);
            M.set_zero_known(r1, c1, dr);
            for (int ri = 0; ri < m; ++ri) {
                for (int ci = 0; ci < n; ++ci) {
                    if (M.get(ri, ci) || (ri == r1 && ci == c1)) continue;
                    bool aff = (ri == r1) || ((r1_before >> ci) & 1u);
                    if (!aff) {
                        int64_t exact = M.delta_add(ri, ci);
                        if (exact != base_a[ri][ci]) {
                            std::cerr << "SELF-TEST FAIL: affected-cell cache mismatch!\n";
                            return 1;
                        }
                    }
                }
            }
            M.set_one_known(r1, c1, -dr);
        }

        M.set_zero(r1, c1); M.set_one(r2, c2);
        W.set_zero_w(r1, c1); W.set_one_w(r2, c2);
        if ((step % 50) == 0) W.bump_violated_weights();

        if (M.viol != M.recompute_viol() || M.deg_sq != M.recompute_deg_sq() || W.M.viol != M.viol) {
            std::cerr << "SELF-TEST FAIL: incremental viol/deg_sq mismatch at step " << step << "\n";
            return 2;
        }
        int64_t exact_w = 0;
        for (int t = 0; t < g_num_triples; ++t) {
            int k = __builtin_popcount(W.M.row[g_t_r1[t]] & W.M.row[g_t_r2[t]] & W.M.row[g_t_r3[t]]);
            if (k != W.tcnt[t]) { std::cerr << "SELF-TEST FAIL: tcnt mismatch\n"; return 3; }
            if (k >= 3) exact_w += (int64_t)W.tw[t] * C3_LUT[k];
        }
        if (exact_w != W.wviol) { std::cerr << "SELF-TEST FAIL: wviol mismatch\n"; return 4; }
    }
    std::cout << "V7_SELF_TEST_OK: 2000 random moves + weighted triple cache + affected-cell cache 100% verified.\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--self-test") return run_self_test();
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " m n target_ones seconds [out_file] [seed1] ...\n";
        return 1;
    }
    int m = std::atoi(argv[1]);
    int n = std::atoi(argv[2]);
    int target = std::atoi(argv[3]);
    double max_seconds = std::atof(argv[4]);
    std::string out_file = (argc >= 6) ? argv[5] : "";

    init_tables(m);
    std::vector<BitMatrix> seeds;
    for (int i = 6; i < argc; ++i) {
        BitMatrix sm;
        if (sm.load_from_file(argv[i], m, n)) seeds.push_back(sm);
    }

    int nthreads = (int)std::thread::hardware_concurrency();
    if (nthreads < 4) nthreads = 4;

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::thread> threads;
    for (int t = 0; t < nthreads; ++t) {
        if (t < 2) threads.emplace_back(worker_elite_polisher, t, m, n, target, max_seconds, std::cref(seeds));
        else if (t < 4) threads.emplace_back(worker_breakout_tabu, t, m, n, target, max_seconds, std::cref(seeds));
        else threads.emplace_back(worker_pt_sa, t, m, n, target, max_seconds, std::cref(seeds));
    }
    for (auto& th : threads) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (g_found.load()) {
        if (g_solution.recompute_viol() != 0 || g_solution.ones != target) {
            std::cerr << "INTERNAL ERROR!\n"; return 2;
        }
        std::cout << "FOUND (" << m << "," << n << ") >= " << target << " in " << elapsed << "s\n";
        if (!out_file.empty()) { std::ofstream out(out_file); out << g_solution.to_string(); }
        return 0;
    }
    std::cerr << "  [v7-global min_viol=" << g_global_min_viol.load() << "]\n";
    std::cout << "NOT_FOUND (" << m << "," << n << ") target=" << target << " in " << elapsed << "s\n";
    return 3;
}
