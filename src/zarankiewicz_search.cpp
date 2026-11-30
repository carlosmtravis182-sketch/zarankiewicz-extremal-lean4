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

    int deg_sq_sum() const {
        int s = 0;
        for (int i = 0; i < m; ++i) s += rdeg[i] * rdeg[i];
        for (int j = 0; j < n; ++j) s += cdeg[j] * cdeg[j];
        return s;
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
        if ((int)lines.size() > target_m) return false;
        clear(target_m, target_n);
        for (int r = 0; r < (int)lines.size(); ++r) {
            int cols = std::min(target_n, (int)lines[r].size());
            for (int c = 0; c < cols; ++c) {
                if (lines[r][c] == '1') set_one(r, c);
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
    // Greedy balanced initialization: add ones minimizing delta_add, breaking ties by rdeg + cdeg + noise
    std::vector<int> cells(m * n);
    for (int i = 0; i < m * n; ++i) cells[i] = i;
    while (M.ones < target) {
        int best_idx = -1;
        int64_t best_score = (1LL << 60);
        // Shuffle subset or scan all
        for (int i = 0; i < m * n; ++i) {
            int r = i / n, c = i % n;
            if (M.get(r, c)) continue;
            int64_t dv = M.delta_add(r, c);
            int64_t sc = dv * 100000LL + (int64_t)(M.rdeg[r] + M.cdeg[c]) * 100LL + (int64_t)rng.randint(80);
            if (sc < best_score) {
                best_score = sc;
                best_idx = i;
            }
        }
        M.set_one(best_idx / n, best_idx % n);
    }
}

void init_from_seed(Matrix& M, const Matrix& seed, int target, FastRNG& rng) {
    M = seed;
    while (M.ones > target) {
        // Remove highest violation one or random
        int best = -1;
        int64_t best_d = 1;
        for (int r = 0; r < M.m; ++r) {
            uint32_t bits = M.row[r];
            while (bits) {
                int c = __builtin_ctz(bits);
                bits &= bits - 1;
                int64_t d = M.delta_remove(r, c) * 100 - M.rdeg[r] - M.cdeg[c] + rng.randint(5);
                if (best == -1 || d < best_d) { best_d = d; best = r * M.n + c; }
            }
        }
        M.set_zero(best / M.n, best % M.n);
    }
    while (M.ones < target) {
        int best = -1;
        int64_t best_sc = (1LL << 60);
        for (int i = 0; i < M.m * M.n; ++i) {
            int r = i / M.n, c = i % M.n;
            if (M.get(r, c)) continue;
            int64_t sc = M.delta_add(r, c) * 100000LL + (int64_t)(M.rdeg[r] + M.cdeg[c]) * 100LL + rng.randint(80);
            if (sc < best_sc) { best_sc = sc; best = i; }
        }
        M.set_one(best / M.n, best % M.n);
    }
}

// Self-test incremental violation updates
void self_test() {
    FastRNG rng(42);
    Matrix M;
    M.clear(14, 19);
    for (int step = 0; step < 2000; ++step) {
        int r = rng.randint(14), c = rng.randint(19);
        if (M.get(r, c)) M.set_zero(r, c);
        else M.set_one(r, c);
        if (step % 100 == 0) {
            int64_t exact = M.recompute_viol();
            if (exact != M.viol) {
                std::cerr << "SELF TEST FAILED: exact=" << exact << " inc=" << M.viol << "\n";
                std::exit(1);
            }
        }
    }
}

std::atomic<bool> g_found{false};
std::mutex g_mtx;
Matrix g_solution;

void worker_tabu(int tid, int m, int n, int target, double max_seconds, const Matrix* seed_mat, bool use_seed) {
    FastRNG rng(0x123456789abcdefULL ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();

    std::vector<int> conflicts;
    conflicts.reserve(m * n);
    int tabu_out[MAXN * MAXN];
    int tabu_in[MAXN * MAXN];

    int restart = 0;
    int64_t global_min_v = (1LL << 60);

    while (!g_found.load(std::memory_order_relaxed)) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= max_seconds) break;

        Matrix M;
        if (use_seed && seed_mat && (restart % 2 == 0)) {
            init_from_seed(M, *seed_mat, target, rng);
            // Apply small random perturbation on later restarts
            if (restart > 0) {
                int kicks = 4 + rng.randint(16);
                for (int k = 0; k < kicks; ++k) {
                    int r1 = rng.randint(m), c1 = rng.randint(n);
                    while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                    int r2 = rng.randint(m), c2 = rng.randint(n);
                    while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                    M.set_zero(r1, c1);
                    M.set_one(r2, c2);
                }
            }
        } else {
            init_balanced(M, m, n, target, rng);
        }
        restart++;

        if (M.viol == 0) {
            std::lock_guard<std::mutex> lk(g_mtx);
            if (!g_found.load()) {
                if (M.recompute_viol() == 0 && M.ones == target) {
                    g_solution = M;
                    g_found.store(true);
                }
            }
            return;
        }

        std::memset(tabu_out, 0, sizeof(tabu_out));
        std::memset(tabu_in, 0, sizeof(tabu_in));

        int base_tenure = 7 + (tid * 3) + rng.randint(12);
        int64_t best_v = M.viol;
        int no_improve = 0;
        int max_no_improve = 12000 + (tid % 4) * 8000;
        double deg_w = (tid % 3 == 0) ? 0.0 : ((tid % 3 == 1) ? 0.002 : 0.01);

        for (int iter = 1; iter <= 250000 && !g_found.load(std::memory_order_relaxed); ++iter) {
            if ((iter & 1023) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= max_seconds) break;
            }

            // Periodically try a 2x2 degree-preserving swap when close to 0
            if (M.viol <= 8 && (iter & 3) == 0 && (tid % 2 == 1)) {
                M.collect_conflict_ones(conflicts);
                if (!conflicts.empty()) {
                    int idx1 = conflicts[rng.randint((int)conflicts.size())];
                    int r1 = idx1 / n, c1 = idx1 % n;
                    // Find best (r2, c2) with M(r2, c2)=1, M(r1, c2)=0, M(r2, c1)=0
                    int64_t best_d = 1000000;
                    int br2 = -1, bc2 = -1;
                    uint32_t zero_c_in_r1 = (~M.row[r1]) & ((1u << n) - 1u);
                    uint32_t zero_r_in_c1 = (~M.col[c1]) & ((1u << m) - 1u);
                    int64_t d_rem1 = M.delta_remove(r1, c1);
                    M.set_zero(r1, c1);
                    uint32_t rm = zero_r_in_c1;
                    while (rm) {
                        int r2 = __builtin_ctz(rm);
                        rm &= rm - 1;
                        uint32_t cm = M.row[r2] & zero_c_in_r1;
                        while (cm) {
                            int c2 = __builtin_ctz(cm);
                            cm &= cm - 1;
                            int64_t d2 = M.delta_remove(r2, c2);
                            M.set_zero(r2, c2);
                            int64_t d3 = M.delta_add(r1, c2);
                            M.set_one(r1, c2);
                            int64_t d4 = M.delta_add(r2, c1);
                            M.set_zero(r1, c2);
                            M.set_one(r2, c2);
                            int64_t tot = d_rem1 + d2 + d3 + d4;
                            if (tot < best_d || (tot == best_d && rng.randint(4) == 0)) {
                                best_d = tot;
                                br2 = r2; bc2 = c2;
                            }
                        }
                    }
                    M.set_one(r1, c1);
                    if (br2 != -1 && best_d <= 0) {
                        M.set_zero(r1, c1);
                        M.set_zero(br2, bc2);
                        M.set_one(r1, bc2);
                        M.set_one(br2, c1);
                        if (M.viol < best_v) { best_v = M.viol; no_improve = 0; }
                        if (M.viol == 0) {
                            std::lock_guard<std::mutex> lk(g_mtx);
                            if (!g_found.load() && M.recompute_viol() == 0 && M.ones == target) {
                                g_solution = M;
                                g_found.store(true);
                            }
                            return;
                        }
                        continue;
                    }
                }
            }

            // Focused conflict swap: remove one conflicting 1, add one 0
            M.collect_conflict_ones(conflicts);
            if (conflicts.empty()) {
                std::lock_guard<std::mutex> lk(g_mtx);
                if (!g_found.load() && M.recompute_viol() == 0 && M.ones == target) {
                    g_solution = M;
                    g_found.store(true);
                }
                return;
            }

            // Sample up to K conflict ones (all if small)
            int nconf = (int)conflicts.size();
            int sample_out = std::min(nconf, (M.viol <= 12) ? nconf : 12);

            int best_out = -1, best_in = -1;
            double best_score = 1e18;

            for (int s = 0; s < sample_out; ++s) {
                int out_idx = (sample_out == nconf) ? conflicts[s] : conflicts[rng.randint(nconf)];
                int ro = out_idx / n, co = out_idx % n;
                bool is_tabu_o = (iter < tabu_out[out_idx]);

                int64_t d_rem = M.delta_remove(ro, co);
                M.set_zero(ro, co);

                // Scan candidate 0s
                for (int ri = 0; ri < m; ++ri) {
                    uint32_t zmask = (~M.row[ri]) & ((1u << n) - 1u);
                    while (zmask) {
                        int ci = __builtin_ctz(zmask);
                        zmask &= zmask - 1;
                        int in_idx = ri * n + ci;
                        if (in_idx == out_idx) continue;

                        int64_t d_add = M.delta_add(ri, ci);
                        int64_t dv = d_rem + d_add;
                        int64_t new_v = M.viol + d_add; // M.viol already has d_rem applied!

                        bool is_tabu = is_tabu_o || (iter < tabu_in[in_idx]);
                        // Aspiration: allow tabu if it reaches a new best (or 0!)
                        if (is_tabu && new_v >= best_v) continue;

                        double sc = (double)dv;
                        if (deg_w > 0.0) {
                            // Delta in sum of squares of degrees (up to constant factor 2)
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
                M.set_one(ro, co);
            }

            if (best_out == -1) {
                // Fallback random swap
                int out_idx = conflicts[rng.randint(nconf)];
                int ri = rng.randint(m), ci = rng.randint(n);
                while (M.get(ri, ci)) { ri = rng.randint(m); ci = rng.randint(n); }
                best_out = out_idx;
                best_in = ri * n + ci;
            }

            M.set_zero(best_out / n, best_out % n);
            M.set_one(best_in / n, best_in % n);

            int tenure = base_tenure + rng.randint(10);
            tabu_in[best_out] = iter + tenure;   // don't immediately re-add removed 1
            tabu_out[best_in] = iter + tenure;   // don't immediately remove added 1

            if (M.viol < best_v) {
                best_v = M.viol;
                no_improve = 0;
                if (best_v < global_min_v) global_min_v = best_v;
            } else {
                no_improve++;
            }

            if (M.viol == 0) {
                std::lock_guard<std::mutex> lk(g_mtx);
                if (!g_found.load() && M.recompute_viol() == 0 && M.ones == target) {
                    g_solution = M;
                    g_found.store(true);
                }
                return;
            }

            if (no_improve >= max_no_improve) {
                // Kick or restart
                if (best_v <= 4 && rng.randint(3) != 0) {
                    // Kick 6..14 cells from current state
                    int kicks = 6 + rng.randint(10);
                    for (int k = 0; k < kicks; ++k) {
                        int r1 = rng.randint(m), c1 = rng.randint(n);
                        while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
                        int r2 = rng.randint(m), c2 = rng.randint(n);
                        while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }
                        M.set_zero(r1, c1);
                        M.set_one(r2, c2);
                    }
                    no_improve = 0;
                } else {
                    break; // fresh restart
                }
            }
        }
    }

    if (tid == 0 && !g_found.load()) {
        std::cerr << "  [t0 finished " << restart << " restarts, min_viol=" << global_min_v << "]\n";
    }
}

void worker_sa(int tid, int m, int n, int target, double max_seconds, const Matrix* seed_mat, bool use_seed) {
    FastRNG rng(0xfedcba9876543210ULL ^ ((uint64_t)(tid + 17) * 0xbf58476d1ce4e5b9ULL) ^
                (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
    auto t0 = std::chrono::steady_clock::now();
    std::vector<int> conflicts;
    conflicts.reserve(m * n);

    int restart = 0;
    while (!g_found.load(std::memory_order_relaxed)) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= max_seconds) break;

        Matrix M;
        if (use_seed && seed_mat && (restart % 2 == 0)) {
            init_from_seed(M, *seed_mat, target, rng);
        } else {
            init_balanced(M, m, n, target, rng);
        }
        restart++;

        double T_start = 1.8 + 0.4 * (tid % 3);
        double T_end = 0.08;
        int steps = 2500000;
        double cool = std::pow(T_end / T_start, 1.0 / steps);
        double T = T_start;

        for (int iter = 0; iter < steps && !g_found.load(std::memory_order_relaxed); ++iter) {
            if ((iter & 16383) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= max_seconds) break;
            }
            if (M.viol == 0) {
                std::lock_guard<std::mutex> lk(g_mtx);
                if (!g_found.load() && M.recompute_viol() == 0 && M.ones == target) {
                    g_solution = M;
                    g_found.store(true);
                }
                return;
            }

            // Pick a random 1 (50% biased to high-conflict via quick probe, 50% uniform)
            int r1, c1;
            if ((iter & 1) == 0 && M.viol <= 30) {
                // Quick random triple probe to find a conflict cell
                M.collect_conflict_ones(conflicts);
                if (conflicts.empty()) continue;
                int idx = conflicts[rng.randint((int)conflicts.size())];
                r1 = idx / n; c1 = idx % n;
            } else {
                r1 = rng.randint(m); c1 = rng.randint(n);
                while (!M.get(r1, c1)) { r1 = rng.randint(m); c1 = rng.randint(n); }
            }

            int r2 = rng.randint(m), c2 = rng.randint(n);
            while (M.get(r2, c2)) { r2 = rng.randint(m); c2 = rng.randint(n); }

            int64_t d1 = M.delta_remove(r1, c1);
            M.set_zero(r1, c1);
            int64_t d2 = M.delta_add(r2, c2);
            int64_t dv = d1 + d2;

            if (dv <= 0 || rng.uniform() < std::exp(-(double)dv / T)) {
                M.set_one(r2, c2);
            } else {
                M.set_one(r1, c1);
            }
            T *= cool;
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
        if (t < nthreads - 2) {
            threads.emplace_back(worker_tabu, t, m, n, target, max_seconds, &seed_mat, use_seed);
        } else {
            threads.emplace_back(worker_sa, t, m, n, target, max_seconds, &seed_mat, use_seed);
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
