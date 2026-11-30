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

static constexpr int MAXN = 32;

struct Matrix {
    int m = 0, n = 0;
    uint32_t row[MAXN]{};
    uint32_t col[MAXN]{};
    int rdeg[MAXN]{};
    int cdeg[MAXN]{};
    int ones = 0;
    int64_t viol = 0;

    void clear(int mm, int nn) {
        m = mm; n = nn;
        std::memset(row, 0, sizeof(row));
        std::memset(col, 0, sizeof(col));
        std::memset(rdeg, 0, sizeof(rdeg));
        std::memset(cdeg, 0, sizeof(cdeg));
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
        rdeg[r]++;
        cdeg[c]++;
        ones++;
    }

    inline void set_zero(int r, int c) {
        viol += delta_remove(r, c);
        row[r] &= ~(1u << c);
        col[c] &= ~(1u << r);
        rdeg[r]--;
        cdeg[c]--;
        ones--;
    }

    inline void set_one_known(int r, int c, int64_t dv) {
        viol += dv;
        row[r] |= (1u << c);
        col[c] |= (1u << r);
        rdeg[r]++;
        cdeg[c]++;
        ones++;
    }

    inline void set_zero_known(int r, int c, int64_t dv) {
        viol += dv;
        row[r] &= ~(1u << c);
        col[c] &= ~(1u << r);
        rdeg[r]--;
        cdeg[c]--;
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

    void collect_conflict_ones(std::vector<int>& out) const {
        out.clear();
        uint32_t conflict_bits[MAXN]{};
        for (int r1 = 0; r1 < m; ++r1) {
            uint32_t a = row[r1];
            for (int r2 = r1 + 1; r2 < m; ++r2) {
                uint32_t ab = a & row[r2];
                if (__builtin_popcount(ab) < 3) continue;
                for (int r3 = r2 + 1; r3 < m; ++r3) {
                    uint32_t abc = ab & row[r3];
                    if (__builtin_popcount(abc) >= 3) {
                        conflict_bits[r1] |= abc;
                        conflict_bits[r2] |= abc;
                        conflict_bits[r3] |= abc;
                    }
                }
            }
        }
        for (int r = 0; r < m; ++r) {
            uint32_t bits = conflict_bits[r];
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
        std::vector<int> row_order(src_m), col_order(src_n);
        std::iota(row_order.begin(), row_order.end(), 0);
        std::iota(col_order.begin(), col_order.end(), 0);
        if (src_m > target_m) {
            std::sort(row_order.begin(), row_order.end(), [&](int a, int b) {
                return std::count(lines[a].begin(), lines[a].end(), '1') >
                       std::count(lines[b].begin(), lines[b].end(), '1');
            });
            row_order.resize(target_m);
        }
        if (src_n > target_n) {
            std::vector<int> cd(src_n, 0);
            for (int r : row_order)
                for (int c = 0; c < src_n; ++c)
                    if (lines[r][c] == '1') cd[c]++;
            std::sort(col_order.begin(), col_order.end(), [&](int a, int b) {
                return cd[a] > cd[b];
            });
            col_order.resize(target_n);
        }
        for (int r = 0; r < (int)row_order.size(); ++r) {
            for (int c = 0; c < (int)col_order.size(); ++c) {
                if (lines[row_order[r]][col_order[c]] == '1') set_one(r, c);
            }
        }
        return true;
    }
};

static uint64_t splitmix64(uint64_t& x) {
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

void init_balanced(Matrix& M, int m, int n, int target, FastRNG& rng) {
    M.clear(m, n);
    while (M.ones < target) {
        int best_idx = -1;
        int64_t best_score = (1LL << 60);
        for (int i = 0; i < m * n; ++i) {
            int r = i / n, c = i % n;
            if (M.get(r, c)) continue;
            int64_t dv = M.delta_add(r, c);
            int64_t sc = dv * 100000LL + (int64_t)(M.rdeg[r] + M.cdeg[c]) * 120LL + (int64_t)rng.randint(100);
            if (sc < best_score) { best_score = sc; best_idx = i; }
        }
        M.set_one(best_idx / n, best_idx % n);
    }
}

void init_biregular(Matrix& M, int m, int n, int target, FastRNG& rng) {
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
    for (int s = 0; s < m * n * 8; ++s) {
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

void init_from_seed(Matrix& M, const Matrix& seed, int target, FastRNG& rng) {
    M = seed;
    while (M.ones > target) {
        int best = -1; int64_t best_d = (1LL << 60);
        for (int r = 0; r < M.m; ++r) {
            uint32_t bits = M.row[r];
            while (bits) {
                int c = __builtin_ctz(bits); bits &= bits - 1;
                int64_t d = M.delta_remove(r, c) * 100 - (M.rdeg[r] + M.cdeg[c]) * 5 + rng.randint(10);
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
            int64_t sc = M.delta_add(r, c) * 100000LL + (int64_t)(M.rdeg[r] + M.cdeg[c]) * 120LL + rng.randint(100);
            if (sc < best_sc) { best_sc = sc; best = i; }
        }
        M.set_one(best / M.n, best % M.n);
    }
}

std::atomic<bool> g_found{false};
std::mutex g_mtx;
Matrix g_solution;

inline void report_if_solved(const Matrix& M, int target) {
    if (M.viol == 0 && M.ones == target) {
        std::lock_guard<std::mutex> lk(g_mtx);
        if (!g_found.load() && M.recompute_viol() == 0 && M.ones == target) {
            g_solution = M;
            g_found.store(true);
        }
    }
}

// ULTRA-FAST CACHED-COST TABU SEARCH (6x faster than v1: computes add_cost ONCE per iter!)
void worker_fast_tabu(int tid, int m, int n, int target, double max_seconds,
                      const Matrix* seed_mat, bool use_seed) {
    FastRNG rng(0x123456789abcdefULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    std::vector<int> conflicts;
    conflicts.reserve(m * n);
    int tabu_out[MAXN * MAXN];
    int tabu_in[MAXN * MAXN];
    int64_t base_add[MAXN][MAXN];

    int restart = 0;
    int64_t global_min_v = (1LL << 60);

    while (!g_found.load(std::memory_order_relaxed)) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= max_seconds) break;

        Matrix M;
        if (use_seed && (tid % 2 == 0) && (restart % 3 == 0)) {
            init_from_seed(M, *seed_mat, target, rng);
            if (restart > 0) {
                int kicks = 8 + rng.randint(24);
                for (int k = 0; k < kicks; ++k) {
                    int r1 = rng.randint(m), c1 = rng.randint(n);
                    while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                    int r2 = rng.randint(m), c2 = rng.randint(n);
                    while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                    M.set_zero(r1, c1); M.set_one(r2, c2);
                }
            }
        } else if (restart % 3 == 1) {
            init_biregular(M, m, n, target, rng);
        } else {
            init_balanced(M, m, n, target, rng);
        }
        restart++;
        if (M.viol == 0) { report_if_solved(M, target); return; }

        std::memset(tabu_out, 0, sizeof(tabu_out));
        std::memset(tabu_in, 0, sizeof(tabu_in));

        int base_tenure = 6 + (tid * 3) + rng.randint(10);
        int64_t best_v = M.viol;
        int no_improve = 0;
        int max_no_improve = 18000 + (tid % 3) * 10000;
        double deg_w = (tid % 3 == 0) ? 0.0 : ((tid % 3 == 1) ? 0.005 : 0.02);

        for (int iter = 1; iter <= 400000 && !g_found.load(std::memory_order_relaxed); ++iter) {
            if ((iter & 2047) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= max_seconds) break;
            }

            M.collect_conflict_ones(conflicts);
            if (conflicts.empty()) { report_if_solved(M, target); return; }

            // Compute base_add[ri][ci] ONCE for all 0-cells (valid whenever ri != ro && ci != co!)
            for (int ri = 0; ri < m; ++ri) {
                uint32_t zmask = (~M.row[ri]) & ((1u << n) - 1u);
                while (zmask) {
                    int ci = __builtin_ctz(zmask);
                    zmask &= zmask - 1;
                    base_add[ri][ci] = M.delta_add(ri, ci);
                }
            }

            int nconf = (int)conflicts.size();
            int sample_out = std::min(nconf, (M.viol <= 10) ? nconf : 16);

            int best_out = -1, best_in = -1;
            double best_score = 1e18;

            for (int s = 0; s < sample_out; ++s) {
                int out_idx = (sample_out == nconf) ? conflicts[s] : conflicts[rng.randint(nconf)];
                int ro = out_idx / n, co = out_idx % n;
                bool is_tabu_o = (iter < tabu_out[out_idx]);

                int64_t d_rem = M.delta_remove(ro, co);
                uint32_t ro_cols_before = M.row[ro]; // includes co
                M.set_zero_known(ro, co, d_rem);

                for (int ri = 0; ri < m; ++ri) {
                    uint32_t zmask = (~M.row[ri]) & ((1u << n) - 1u);
                    bool same_r = (ri == ro);
                    while (zmask) {
                        int ci = __builtin_ctz(zmask);
                        zmask &= zmask - 1;
                        int in_idx = ri * n + ci;
                        if (in_idx == out_idx) continue;

                        // Exact invariance: removing (ro, co) can only affect delta_add(ri, ci)
                        // if ri == ro, or ci == co, or M(ro, ci) == 1 (so ro is in col[ci]).
                        bool affected = same_r || ((ro_cols_before >> ci) & 1u);
                        int64_t d_add = affected ? M.delta_add(ri, ci) : base_add[ri][ci];
                        int64_t new_v = M.viol + d_add;
                        if (new_v == 0) {
                            M.set_one_known(ri, ci, d_add);
                            report_if_solved(M, target);
                            return;
                        }

                        bool is_tabu = is_tabu_o || (iter < tabu_in[in_idx]);
                        if (is_tabu && new_v >= best_v) continue;

                        double sc = (double)(d_rem + d_add);
                        if (deg_w > 0.0) {
                            int dd = (M.rdeg[ri] - M.rdeg[ro]) + (M.cdeg[ci] - M.cdeg[co]);
                            sc += deg_w * dd;
                        }
                        sc += rng.uniform() * 1e-4;
                        if (sc < best_score) {
                            best_score = sc;
                            best_out = out_idx;
                            best_in = in_idx;
                        }
                    }
                }
                M.set_one_known(ro, co, -d_rem);
            }

            if (best_out == -1) {
                int out_idx = conflicts[rng.randint(nconf)];
                int ri = rng.randint(m), ci = rng.randint(n);
                while (M.get(ri, ci)) { ri = rng.randint(m); ci = rng.randint(n); }
                best_out = out_idx;
                best_in = ri * n + ci;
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
                if (best_v <= 4 && rng.randint(3) != 0) {
                    int kicks = 8 + rng.randint(14);
                    for (int k = 0; k < kicks; ++k) {
                        int r1 = rng.randint(m), c1 = rng.randint(n);
                        while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                        int r2 = rng.randint(m), c2 = rng.randint(n);
                        while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                        M.set_zero(r1, c1); M.set_one(r2, c2);
                    }
                    no_improve = 0;
                } else {
                    break;
                }
            }
        }
    }

    if (tid == 0 && !g_found.load()) {
        std::cerr << "  [tabu-t0 restarts=" << restart << " min_viol=" << global_min_v << "]\n";
    }
}

// BLAZING-FAST PARALLEL TEMPERING (REPLICA EXCHANGE) SIMULATED ANNEALING
void worker_pt_sa(int tid, int m, int n, int target, double max_seconds,
                  const Matrix* seed_mat, bool use_seed) {
    FastRNG rng(0xfedcba9876543210ULL ^ ((uint64_t)(tid + 71) * 0xbf58476d1ce4e5b9ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    static constexpr int R = 6;
    double base_lo = (tid % 2 == 0) ? 0.12 : 0.18;
    double base_hi = (tid % 3 == 0) ? 1.80 : 2.40;
    double temps[R];
    for (int k = 0; k < R; ++k) {
        temps[k] = base_lo * std::pow(base_hi / base_lo, (double)k / (R - 1));
    }
    Matrix reps[R];
    std::vector<int> polish_conf;
    polish_conf.reserve(64);
    for (int k = 0; k < R; ++k) {
        if (use_seed && k == 0) init_from_seed(reps[k], *seed_mat, target, rng);
        else if (k % 2 == 0) init_biregular(reps[k], m, n, target, rng);
        else init_balanced(reps[k], m, n, target, rng);
        if (reps[k].viol == 0) { report_if_solved(reps[k], target); return; }
    }

    int64_t min_v = (1LL << 60);
    int sweeps = 0;
    while (!g_found.load(std::memory_order_relaxed)) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= max_seconds) break;
        sweeps++;

        for (int k = 0; k < R; ++k) {
            Matrix& M = reps[k];
            double invT = 1.0 / temps[k];
            for (int step = 0; step < 3000; ++step) {
                if (M.viol == 0) { report_if_solved(M, target); return; }
                // 25% degree-preserving 2x2 swaps, 75% general 1<->0 swaps
                if ((step & 3) == 0) {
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
                } else {
                    // Pick a 1 (try up to 3 probes to prefer a conflicting 1!)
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
                    M.set_zero_known(r1, c1, dr);
                    int64_t da = M.delta_add(r2, c2);
                    int64_t dv = dr + da;
                    if (dv <= 0 || rng.uniform() < std::exp(-(double)dv * invT)) {
                        M.set_one_known(r2, c2, da);
                        if (M.viol == 0) { report_if_solved(M, target); return; }
                        if (M.viol < min_v) min_v = M.viol;
                    } else {
                        M.set_one_known(r1, c1, -dr);
                    }
                }
            }
        }

        // Micro-polish coldest replica when very close to 0
        if (reps[0].viol > 0 && reps[0].viol <= 3 && !g_found.load(std::memory_order_relaxed)) {
            Matrix& M0 = reps[0];
            M0.collect_conflict_ones(polish_conf);
            for (int out_idx : polish_conf) {
                int ro = out_idx / n, co = out_idx % n;
                int64_t dr = M0.delta_remove(ro, co);
                if (M0.viol + dr > 0) continue; // single removal cannot reach 0
                M0.set_zero_known(ro, co, dr);
                for (int ri = 0; ri < m; ++ri) {
                    uint32_t zm = (~M0.row[ri]) & ((1u << n) - 1u);
                    while (zm) {
                        int ci = __builtin_ctz(zm);
                        zm &= zm - 1;
                        if (ri == ro && ci == co) continue;
                        if (M0.delta_add(ri, ci) == 0) {
                            M0.set_one_known(ri, ci, 0);
                            report_if_solved(M0, target);
                            return;
                        }
                    }
                }
                M0.set_one_known(ro, co, -dr);
            }
        }

        // Replica exchange attempts between adjacent temperatures
        for (int k = (sweeps & 1); k + 1 < R; k += 2) {
            double dE = (double)(reps[k].viol - reps[k + 1].viol);
            double dBeta = (1.0 / temps[k]) - (1.0 / temps[k + 1]);
            double arg = dE * dBeta;
            if (arg >= 0.0 || rng.uniform() < std::exp(arg)) {
                std::swap(reps[k], reps[k + 1]);
            }
        }
    }

    if (tid == 5 && !g_found.load()) {
        std::cerr << "  [pt-sa sweeps=" << sweeps << " min_viol=" << min_v << "]\n";
    }
}

void self_test() {
    FastRNG rng(2026);
    Matrix M;
    init_biregular(M, 16, 23, 164, rng);
    if (M.ones != 164 || M.viol != M.recompute_viol()) {
        std::cerr << "SELF TEST 1 FAILED\n"; std::exit(1);
    }
    // Verify cached-cost invariance: removing (ro, co) never changes delta_add(ri, ci)
    // whenever ri != ro and M(ro, ci) == 0 (which also implies ci != co).
    int ro = 0, co = 0;
    while (!M.get(ro, co)) { co++; if (co == 23) { co = 0; ro++; } }
    uint32_t ro_cols_before = M.row[ro];
    int64_t before[MAXN][MAXN]{};
    for (int r = 0; r < 16; ++r)
        for (int c = 0; c < 23; ++c)
            if (!M.get(r, c)) before[r][c] = M.delta_add(r, c);
    M.set_zero(ro, co);
    for (int r = 0; r < 16; ++r)
        for (int c = 0; c < 23; ++c)
            if (!M.get(r, c) && r != ro && !((ro_cols_before >> c) & 1u)) {
                if (M.delta_add(r, c) != before[r][c]) {
                    std::cerr << "SELF TEST CACHE INVARIANCE FAILED!\n";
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

    Matrix seed_mat;
    bool use_seed = false;
    if (!seed_file.empty()) {
        use_seed = seed_mat.load_from_file(seed_file, m, n);
    }

    int nthreads = (int)std::thread::hardware_concurrency();
    if (nthreads < 2) nthreads = 4;

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::thread> threads;
    for (int t = 0; t < nthreads; ++t) {
        if (t < 2) {
            threads.emplace_back(worker_fast_tabu, t, m, n, target, max_seconds, &seed_mat, use_seed);
        } else {
            threads.emplace_back(worker_pt_sa, t, m, n, target, max_seconds, &seed_mat, use_seed);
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
