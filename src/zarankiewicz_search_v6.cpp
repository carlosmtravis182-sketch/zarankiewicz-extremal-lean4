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
static constexpr int MAXT = 816;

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
                g_t_r1[id] = (uint16_t)a; g_t_r2[id] = (uint16_t)b; g_t_r3[id] = (uint16_t)c;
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

// Initializers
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
        // Shuffle first, then stable_sort by cd[a] > cd[b] (strict weak ordering; avoids UB)
        for (int i = n - 1; i > 0; --i) std::swap(cols[i], cols[rng.randint(i + 1)]);
        std::stable_sort(cols.begin(), cols.end(), [&](int a, int b) {
            return cd[a] > cd[b];
        });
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

std::atomic<bool> g_found{false};
std::mutex g_mtx;
BitMatrix g_solution;

// Shared Elite Pool of low-violation states (viol <= 2) discovered by ANY worker!
std::mutex g_pool_mtx;
std::vector<BitMatrix> g_elite_pool;
std::unordered_set<uint64_t> g_elite_hashes;

inline void report_if_solved(const BitMatrix& M, int target) {
    if (M.viol == 0 && M.ones == target) {
        std::lock_guard<std::mutex> lk(g_mtx);
        if (!g_found.load() && M.recompute_viol() == 0 && M.ones == target) {
            g_solution = M;
            g_found.store(true);
        }
    }
}

inline void submit_elite(const BitMatrix& M) {
    if (M.viol <= 0 || M.viol > 2) return;
    uint64_t h = M.hash64();
    std::lock_guard<std::mutex> lk(g_pool_mtx);
    if (g_elite_hashes.size() >= 8192) g_elite_hashes.clear();
    if (g_elite_hashes.insert(h).second) {
        if (g_elite_pool.size() < 256) g_elite_pool.push_back(M);
        else if (M.viol == 1 || g_elite_pool[h & 255].viol > 1) g_elite_pool[h & 255] = M;
    }
}

// =========================================================================
// AUGMENTING EJECTION-CHAIN BFS ON THE viol == 1 MANIFOLD!
// From a viol == 1 state, explores chains of (remove 1 conflicting cell,
// add 1 cell with delta_add <= 1) up to `max_nodes` states looking for viol == 0!
// =========================================================================
bool ejection_chain_bfs(BitMatrix start, int target, int max_nodes, FastRNG& rng) {
    if (start.viol == 0) { report_if_solved(start, target); return true; }
    if (start.viol > 2) return false;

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
        cur.collect_conflict_ones(conf);
        // Shuffle conflicts for diversity
        for (int i = (int)conf.size() - 1; i > 0; --i) std::swap(conf[i], conf[rng.randint(i + 1)]);

        for (int out_idx : conf) {
            int ro = out_idx / cur.n, co = out_idx % cur.n;
            int64_t dr = cur.delta_remove(ro, co);
            if (cur.viol + dr > 1) continue; // must drop to 0 (if viol=1) or <=1 (if viol=2)
            cur.set_zero_known(ro, co, dr);
            int64_t v_after_rem = cur.viol;

            // Scan all 0-cells: if delta_add == 0 && v_after_rem == 0 -> SOLVED!!
            // Otherwise if v_after_rem + delta_add == 1 -> push to BFS queue!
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
                        if (visited.insert(h).second) {
                            frontier.push_back(cur);
                        }
                        cur.set_zero_known(ri, ci, -da);
                    }
                }
            }
            cur.set_one_known(ro, co, -dr);
        }
    }
    return false;
}

// WORKER A: ELITE EJECTION-CHAIN + FOCUSED TABU POLISHER (Cores 0..1)
void worker_elite_polisher(int tid, int m, int n, int target, double max_seconds,
                           const std::vector<BitMatrix>& seeds) {
    FastRNG rng(0x7777777712345678ULL ^ ((uint64_t)(tid + 13) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();
    int polished = 0;
    size_t cursor = 0;

    // Also run short fast Tabu bursts when pool is empty!
    std::vector<int> conf;
    conf.reserve(m * n);
    int tabu_out[MAXM * MAXN], tabu_in[MAXM * MAXN];
    int64_t base_add[MAXM][MAXN];

    while (!g_found.load(std::memory_order_relaxed)) {
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;

        BitMatrix M;
        bool got_elite = false;
        {
            std::lock_guard<std::mutex> lk(g_pool_mtx);
            if (!g_elite_pool.empty()) {
                // Pick an elite state (prefer viol==1!)
                int best_i = -1;
                for (int tries = 0; tries < 8; ++tries) {
                    size_t idx = (cursor + tries) % g_elite_pool.size();
                    if (best_i == -1 || g_elite_pool[idx].viol < g_elite_pool[best_i].viol)
                        best_i = (int)idx;
                }
                cursor = (best_i + 1) % g_elite_pool.size();
                M = g_elite_pool[best_i];
                got_elite = true;
            }
        }

        if (got_elite) {
            polished++;
            // 1. Augmenting Ejection-Chain BFS up to 180 nodes!
            if (ejection_chain_bfs(M, target, 180, rng)) return;
            // 2. Also try 2-step random kick + fast tabu recovery from this elite state!
            int kicks = 2 + rng.randint(4);
            for (int k = 0; k < kicks; ++k) {
                int r1 = rng.randint(m), c1 = rng.randint(n);
                while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                int r2 = rng.randint(m), c2 = rng.randint(n);
                while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                M.set_zero(r1, c1); M.set_one(r2, c2);
            }
        } else {
            if (!seeds.empty() && rng.randint(2) == 0) {
                init_from_seed(M, seeds[rng.randint((int)seeds.size())], target, rng);
                int kicks = 6 + rng.randint(18);
                for (int k = 0; k < kicks; ++k) {
                    int r1 = rng.randint(m), c1 = rng.randint(n);
                    while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                    int r2 = rng.randint(m), c2 = rng.randint(n);
                    while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                    M.set_zero(r1, c1); M.set_one(r2, c2);
                }
            } else {
                init_biregular(M, m, n, target, rng);
            }
        }

        if (M.viol == 0) { report_if_solved(M, target); return; }

        // Short high-intensity cached-cost Tabu burst (2500 iters)
        std::memset(tabu_out, 0, sizeof(tabu_out));
        std::memset(tabu_in, 0, sizeof(tabu_in));
        int64_t best_v = M.viol;
        int tenure_base = 4 + rng.randint(8);

        for (int iter = 1; iter <= 2500 && !g_found.load(std::memory_order_relaxed); ++iter) {
            if ((iter & 255) == 0) {
                if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_seconds) break;
            }
            if (M.viol <= 1) {
                if (ejection_chain_bfs(M, target, 120, rng)) return;
                submit_elite(M);
            }
            M.collect_conflict_ones(conf);
            if (conf.empty()) { report_if_solved(M, target); return; }

            for (int ri = 0; ri < m; ++ri) {
                uint32_t zm = (~M.row[ri]) & ((1u << n) - 1u);
                while (zm) { int ci = __builtin_ctz(zm); zm &= zm - 1; base_add[ri][ci] = M.delta_add(ri, ci); }
            }

            int nconf = (int)conf.size();
            int sample_out = std::min(nconf, (M.viol <= 10) ? nconf : 14);
            int best_out = -1, best_in = -1;
            double best_sc = 1e18;

            for (int s = 0; s < sample_out; ++s) {
                int out_idx = (sample_out == nconf) ? conf[s] : conf[rng.randint(nconf)];
                int ro = out_idx / n, co = out_idx % n;
                bool is_to = (iter < tabu_out[out_idx]);
                int64_t dr = M.delta_remove(ro, co);
                uint32_t ro_before = M.row[ro];
                M.set_zero_known(ro, co, dr);

                for (int ri = 0; ri < m; ++ri) {
                    uint32_t zm = (~M.row[ri]) & ((1u << n) - 1u);
                    bool sr = (ri == ro);
                    while (zm) {
                        int ci = __builtin_ctz(zm); zm &= zm - 1;
                        int in_idx = ri * n + ci;
                        if (in_idx == out_idx) continue;
                        bool aff = sr || ((ro_before >> ci) & 1u);
                        int64_t da = aff ? M.delta_add(ri, ci) : base_add[ri][ci];
                        int64_t nv = M.viol + da;
                        if (nv == 0) { M.set_one_known(ri, ci, da); report_if_solved(M, target); return; }
                        if ((is_to || iter < tabu_in[in_idx]) && nv >= best_v) continue;
                        double sc = (double)(dr + da) + rng.uniform() * 1e-4;
                        if (sc < best_sc) { best_sc = sc; best_out = out_idx; best_in = in_idx; }
                    }
                }
                M.set_one_known(ro, co, -dr);
            }
            if (best_out == -1) break;
            M.set_zero(best_out / n, best_out % n);
            M.set_one(best_in / n, best_in % n);
            int ten = tenure_base + rng.randint(8);
            tabu_in[best_out] = iter + ten;
            tabu_out[best_in] = iter + ten;
            if (M.viol < best_v) { best_v = M.viol; if (best_v <= 2) submit_elite(M); }
        }
    }
    if (tid == 0 && !g_found.load()) {
        std::cerr << "  [polisher-t0 polished=" << polished << " pool=" << g_elite_hashes.size() << "]\n";
    }
}

// WORKER B: ULTRA-FAST BITMASK PARALLEL TEMPERING SA + ELITE FEEDING (Cores 2..7)
void worker_pt_sa(int tid, int m, int n, int target, double max_seconds,
                  const std::vector<BitMatrix>& seeds) {
    FastRNG rng(0xfedcba9876543210ULL ^ ((uint64_t)(tid + 71) * 0xbf58476d1ce4e5b9ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    static constexpr int R = 6;
    double base_lo = (tid % 3 == 0) ? 0.08 : ((tid % 3 == 1) ? 0.13 : 0.19);
    double base_hi = (tid % 2 == 0) ? 1.80 : 2.60;
    double temps[R];
    for (int k = 0; k < R; ++k) temps[k] = base_lo * std::pow(base_hi / base_lo, (double)k / (R - 1));
    double deg_pen = (tid == 4) ? 0.015 : ((tid == 5) ? 0.05 : 0.0);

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

            for (int step = 0; step < 3500; ++step) {
                if (M.viol == 0) { report_if_solved(M, target); return; }
                if ((step & 3) == 0) {
                    // 25% degree-preserving 2x2 swap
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
                    } else if (M.viol < min_v) {
                        min_v = M.viol;
                        if (M.viol <= 2) submit_elite(M);
                    }
                } else {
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
                    if (M.viol + da == 0) { M.set_one_known(r2, c2, da); report_if_solved(M, target); return; }
                    int64_t ddsq = (2 * M.rdeg[r2] + 1 + 2 * M.cdeg[c2] + 1) + (M.deg_sq - dsq0);
                    double dE = (double)(dr + da) + dp * (double)ddsq;
                    if (dE <= 0.0 || rng.uniform() < std::exp(-dE * invT)) {
                        M.set_one_known(r2, c2, da);
                        if (M.viol < min_v) min_v = M.viol;
                        if (M.viol <= 1) submit_elite(M);
                    } else {
                        M.set_one_known(r1, c1, -dr);
                    }
                }
            }
        }

        // Feed coldest replicas into elite pool & run fast inline ejection chain on viol==1!
        if (reps[0].viol <= 2) {
            submit_elite(reps[0]);
            if (reps[0].viol == 1 && (sweeps & 3) == 0) {
                if (ejection_chain_bfs(reps[0], target, 60, rng)) return;
            }
        }

        // Replica exchange (exact Hamiltonian including deg_pen * deg_sq)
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

        // Periodic hot-replica refresh to explore brand new basins
        if ((sweeps & 127) == 0) {
            if (rng.randint(2) == 0) init_biregular(reps[R - 1], m, n, target, rng);
            else init_balanced(reps[R - 1], m, n, target, rng);
        }
    }

    if (tid == 2 && !g_found.load()) {
        std::cerr << "  [pt-sa-t2 sweeps=" << sweeps << " min_viol=" << min_v << "]\n";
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
        if (t < 2) threads.emplace_back(worker_elite_polisher, t, m, n, target, max_seconds, std::cref(seeds));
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
    std::cout << "NOT_FOUND (" << m << "," << n << ") target=" << target << " in " << elapsed << "s\n";
    return 3;
}
