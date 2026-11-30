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
// ALTERNATING ROW + COLUMN EXACT k-REPACKING LNS FOR Z(m, n, 3, 3)
// Explores the exact K_{3,3}-free manifold (0 violations) by alternating
// exact 1/2/3-column repacking AND exact 1/2/3-row repacking (via transpose),
// with uint32_t bitmasks supporting both orientations up to dim <= 24.
// =========================================================================

static constexpr int MAXD = 24;
static constexpr int MAXT = 2024; // C(24, 3)

struct PairBit { uint8_t a, b; uint16_t tid; };

struct TripleTable {
    int dim = 0;
    int num_triples = 0;
    uint16_t tid[MAXD][MAXD][MAXD]{};
    std::vector<PairBit> ending_at[MAXD];

    void init(int d) {
        dim = d;
        num_triples = 0;
        std::memset(tid, 0, sizeof(tid));
        for (int r = 0; r < MAXD; ++r) ending_at[r].clear();
        for (int a = 0; a < d; ++a)
            for (int b = a + 1; b < d; ++b)
                for (int c = b + 1; c < d; ++c) {
                    uint16_t id = (uint16_t)num_triples++;
                    tid[a][b][c] = tid[a][c][b] = id;
                    tid[b][a][c] = tid[b][c][a] = id;
                    tid[c][a][b] = tid[c][b][a] = id;
                    ending_at[c].push_back({(uint8_t)a, (uint8_t)b, id});
                }
    }
};

static TripleTable g_tbl_col; // indexed by rows 0..m-1 (when repacking columns)
static TripleTable g_tbl_row; // indexed by cols 0..n-1 (when repacking rows)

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

struct VecMatrix {
    int rows = 0; // bit width of each vector (<= MAXD)
    int cols = 0; // number of vectors (<= MAXD)
    uint32_t vec[MAXD]{};
    uint8_t  tcnt[MAXT]{};
    int ones = 0;
    const TripleTable* tbl = nullptr;

    void clear(int r, int c, const TripleTable* t) {
        rows = r; cols = c; tbl = t;
        std::memset(vec, 0, sizeof(vec));
        std::memset(tcnt, 0, sizeof(tcnt));
        ones = 0;
    }

    inline void add_triples(uint32_t mask) {
        uint32_t x = mask;
        int bits[MAXD], nb = 0;
        while (x) { bits[nb++] = __builtin_ctz(x); x &= x - 1; }
        for (int i = 0; i < nb; ++i)
            for (int j = i + 1; j < nb; ++j)
                for (int k = j + 1; k < nb; ++k)
                    tcnt[tbl->tid[bits[i]][bits[j]][bits[k]]]++;
    }

    inline void rem_triples(uint32_t mask) {
        uint32_t x = mask;
        int bits[MAXD], nb = 0;
        while (x) { bits[nb++] = __builtin_ctz(x); x &= x - 1; }
        for (int i = 0; i < nb; ++i)
            for (int j = i + 1; j < nb; ++j)
                for (int k = j + 1; k < nb; ++k)
                    tcnt[tbl->tid[bits[i]][bits[j]][bits[k]]]--;
    }

    void set_vec(int c, uint32_t new_mask) {
        if (vec[c]) {
            rem_triples(vec[c]);
            ones -= __builtin_popcount(vec[c]);
        }
        vec[c] = new_mask;
        if (new_mask) {
            add_triples(new_mask);
            ones += __builtin_popcount(new_mask);
        }
    }

    void from_transpose(const VecMatrix& other, const TripleTable* new_tbl) {
        clear(other.cols, other.rows, new_tbl);
        for (int r = 0; r < other.rows; ++r) {
            uint32_t mask = 0;
            for (int c = 0; c < other.cols; ++c) {
                if ((other.vec[c] >> r) & 1u) mask |= (1u << c);
            }
            set_vec(r, mask);
        }
    }

    bool verify_k33_free() const {
        for (int r1 = 0; r1 < rows; ++r1)
            for (int r2 = r1 + 1; r2 < rows; ++r2)
                for (int r3 = r2 + 1; r3 < rows; ++r3) {
                    uint32_t tm = (1u << r1) | (1u << r2) | (1u << r3);
                    int cnt = 0;
                    for (int c = 0; c < cols; ++c) if ((vec[c] & tm) == tm) cnt++;
                    if (cnt >= 3) return false;
                    if (cnt != tcnt[tbl->tid[r1][r2][r3]]) return false;
                }
        int tot = 0;
        for (int c = 0; c < cols; ++c) tot += __builtin_popcount(vec[c]);
        return tot == ones;
    }

    std::string to_string() const {
        std::string s;
        s.reserve(rows * (cols + 1));
        for (int r = 0; r < rows; ++r) {
            for (int c = 0; c < cols; ++c) s.push_back(((vec[c] >> r) & 1u) ? '1' : '0');
            s.push_back('\n');
        }
        return s;
    }

    bool load_from_file(const std::string& path, int target_m, int target_n, const TripleTable* t) {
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
        clear(target_m, target_n, t);
        int use_n = std::min(src_n, target_n);
        for (int c = 0; c < use_n; ++c) {
            uint32_t mask = 0;
            for (int r = 0; r < target_m; ++r)
                if (lines[r][c] == '1') mask |= (1u << r);
            set_vec(c, mask);
        }
        return verify_k33_free();
    }
};

// Enumerate valid masks with popcount >= min_w containing no triple with tcnt >= 2,
// with a hard cap on DFS nodes so dim=23 stays blazingly fast (< 1 ms!).
static void enumerate_valid(const VecMatrix& M, int min_w, std::vector<uint32_t>& out,
                            int max_out, int max_nodes, FastRNG& rng) {
    out.clear();
    const TripleTable& tbl = *M.tbl;
    int d = M.rows;

    // Randomize bit exploration order slightly only if d > 16 and we might hit cap?
    // Keep canonical order 0..d-1 so ending_at[r] works directly with zero overhead!
    int nodes = 0;
    auto dfs = [&](auto&& self, int r, uint32_t mask, int w) -> void {
        if (w + (d - r) < min_w) return;
        if (nodes >= max_nodes || (int)out.size() >= max_out) return;
        nodes++;
        if (r == d) {
            out.push_back(mask);
            return;
        }
        bool ok = true;
        if (w >= 2) {
            for (const auto& pb : tbl.ending_at[r]) {
                if (((mask >> pb.a) & 1u) && ((mask >> pb.b) & 1u)) {
                    if (M.tcnt[pb.tid] >= 2) { ok = false; break; }
                }
            }
        }
        if (ok) self(self, r + 1, mask | (1u << r), w + 1);
        self(self, r + 1, mask, w);
    };
    dfs(dfs, 0, 0, 0);
    (void)rng;
}

static inline bool has_triple_ge(uint32_t inter, const VecMatrix& M, uint8_t thresh) {
    if (__builtin_popcount(inter) < 3) return false;
    int bits[MAXD], nb = 0;
    uint32_t x = inter;
    while (x) { bits[nb++] = __builtin_ctz(x); x &= x - 1; }
    const TripleTable& tbl = *M.tbl;
    for (int i = 0; i < nb; ++i)
        for (int j = i + 1; j < nb; ++j)
            for (int k = j + 1; k < nb; ++k)
                if (M.tcnt[tbl.tid[bits[i]][bits[j]][bits[k]]] >= thresh) return true;
    return false;
}

static bool exact_repack_k(VecMatrix& M, const int* idxs, int k, int min_single_w,
                           int min_accept_sum, FastRNG& rng, int max_cands_cap = 3500) {
    uint32_t saved[4];
    for (int i = 0; i < k; ++i) {
        saved[i] = M.vec[idxs[i]];
        M.set_vec(idxs[i], 0);
    }

    std::vector<uint32_t> cands;
    cands.reserve(2048);
    // Keep enumeration fast even for d=23: try min_single_w; if too few, lower by 1
    int node_cap = (M.rows <= 16) ? 500000 : 120000;
    enumerate_valid(M, min_single_w, cands, 12000, node_cap, rng);
    if ((int)cands.size() < k && min_single_w > 1) {
        enumerate_valid(M, min_single_w - 1, cands, 12000, node_cap, rng);
    }
    if ((int)cands.size() < k) {
        for (int i = 0; i < k; ++i) M.set_vec(idxs[i], saved[i]);
        return false;
    }

    for (int i = (int)cands.size() - 1; i > 0; --i) std::swap(cands[i], cands[rng.randint(i + 1)]);
    std::stable_sort(cands.begin(), cands.end(), [](uint32_t a, uint32_t b) {
        return __builtin_popcount(a) > __builtin_popcount(b);
    });
    if ((int)cands.size() > max_cands_cap) cands.resize(max_cands_cap);

    int nc = (int)cands.size();
    std::vector<uint8_t> cw(nc);
    for (int i = 0; i < nc; ++i) cw[i] = (uint8_t)__builtin_popcount(cands[i]);

    int best_sum = min_accept_sum - 1;
    uint32_t best_pick[4]{};
    int ties = 0;

    if (k == 1) {
        if (cw[0] >= min_accept_sum) {
            best_sum = cw[0];
            // Random tie-break among max-weight candidates
            int cnt = 0;
            for (int i = 0; i < nc && cw[i] == cw[0]; ++i) cnt++;
            best_pick[0] = cands[rng.randint(cnt)];
            ties = 1;
        }
    } else if (k == 2) {
        int lim = std::min(nc, 2500);
        for (int i = 0; i < lim; ++i) {
            if (cw[i] + cw[i] < best_sum) break;
            for (int j = i + 1; j < lim; ++j) {
                int s = cw[i] + cw[j];
                if (s < best_sum) break;
                if (s == best_sum && ties >= 64) continue;
                if (has_triple_ge(cands[i] & cands[j], M, 1)) continue;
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
        int lim = std::min(nc, 750);
        std::vector<int> adj;
        adj.reserve(256);
        for (int i = 0; i < lim; ++i) {
            if (3 * cw[i] < best_sum) break;
            adj.clear();
            for (int j = i + 1; j < lim; ++j) {
                if (cw[i] + 2 * cw[j] < best_sum) break;
                if (!has_triple_ge(cands[i] & cands[j], M, 1)) adj.push_back(j);
            }
            int na = (int)adj.size();
            for (int a = 0; a < na; ++a) {
                int j = adj[a];
                if (cw[i] + cw[j] + cw[j] < best_sum) break;
                uint32_t ij = cands[i] & cands[j];
                for (int b = a + 1; b < na; ++b) {
                    int l = adj[b];
                    int s = cw[i] + cw[j] + cw[l];
                    if (s < best_sum) break;
                    if (s == best_sum && ties >= 32) continue;
                    if (__builtin_popcount(ij & cands[l]) >= 3) continue;
                    if (has_triple_ge(cands[j] & cands[l], M, 1)) continue;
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

    if (ties == 0) {
        for (int i = 0; i < k; ++i) M.set_vec(idxs[i], saved[i]);
        return false;
    }

    for (int i = 0; i < k; ++i) M.set_vec(idxs[i], best_pick[i]);
    return true;
}

static void pick_subset_biased(const VecMatrix& M, int k, int* out, FastRNG& rng, bool bias_min) {
    int n = M.cols;
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    if (bias_min && rng.randint(100) < 60) {
        // Put lowest-weight vector first, then random others
        int min_w = 999;
        for (int c = 0; c < n; ++c) min_w = std::min(min_w, (int)__builtin_popcount(M.vec[c]));
        std::vector<int> mins;
        for (int c = 0; c < n; ++c) if ((int)__builtin_popcount(M.vec[c]) <= min_w + 1) mins.push_back(c);
        int first = mins[rng.randint((int)mins.size())];
        out[0] = first;
        int got = 1;
        while (got < k) {
            int cand = rng.randint(n);
            bool dup = false;
            for (int j = 0; j < got; ++j) if (out[j] == cand) { dup = true; break; }
            if (!dup) out[got++] = cand;
        }
        return;
    }
    for (int i = 0; i < k; ++i) {
        int j = i + rng.randint(n - i);
        std::swap(perm[i], perm[j]);
        out[i] = perm[i];
    }
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "Usage: " << argv[0] << " <m> <n> <seed_file> <out_file> <seconds> [threads=8] [target_ones=0]\n";
        return 1;
    }
    int m = std::stoi(argv[1]);
    int n = std::stoi(argv[2]);
    std::string seed_file = argv[3];
    std::string out_file = argv[4];
    double seconds = std::stod(argv[5]);
    int threads = (argc >= 7) ? std::stoi(argv[6]) : 8;
    int target_ones = (argc >= 8) ? std::stoi(argv[7]) : 0;

    if (m > MAXD || n > MAXD) {
        std::cerr << "Dimensions exceed MAXD=" << MAXD << "\n";
        return 1;
    }
    g_tbl_col.init(m);
    g_tbl_row.init(n);

    VecMatrix initial;
    if (!initial.load_from_file(seed_file, m, n, &g_tbl_col)) {
        std::cerr << "Failed to load valid K_{3,3}-free seed from " << seed_file << "\n";
        return 1;
    }

    std::atomic<int> g_best_ones(initial.ones);
    std::atomic<bool> g_stop(false);
    std::mutex g_mtx;
    VecMatrix g_best = initial;

    std::cout << "[ALT-LNS] Starting (" << m << "," << n << ") from " << initial.ones
              << " ones, " << threads << " threads, " << seconds << "s...\n" << std::flush;

    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        FastRNG rng(0x9e3779b97f4a7c15ULL * (uint64_t)(tid + 1) ^ (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        VecMatrix cur;
        {
            std::lock_guard<std::mutex> lk(g_mtx);
            cur = g_best;
        }
        bool is_row_view = false; // false => cur is (rows=m, cols=n); true => cur is (rows=n, cols=m)
        int stagn = 0;

        auto to_col_view = [&](const VecMatrix& v, bool row_view) -> VecMatrix {
            if (!row_view) return v;
            VecMatrix tmp;
            tmp.from_transpose(v, &g_tbl_col);
            return tmp;
        };

        auto maybe_record = [&](const VecMatrix& v, bool row_view) {
            if (v.ones > g_best_ones.load(std::memory_order_relaxed)) {
                VecMatrix canon = to_col_view(v, row_view);
                if (!canon.verify_k33_free()) return;
                std::lock_guard<std::mutex> lk(g_mtx);
                if (canon.ones > g_best.ones) {
                    g_best = canon;
                    g_best_ones.store(canon.ones, std::memory_order_relaxed);
                    std::ofstream out(out_file);
                    out << canon.to_string();
                    out.close();
                    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    std::cout << "  [NEW BEST] (" << m << "," << n << ") = " << canon.ones
                              << " (thread " << tid << ", " << (row_view ? "ROW" : "COL")
                              << " phase, t=" << dt << "s)\n" << std::flush;
                    if (target_ones > 0 && canon.ones >= target_ones) g_stop.store(true);
                }
            }
        };

        int iter = 0;
        while (!g_stop.load(std::memory_order_relaxed)) {
            if ((iter & 15) == 0) {
                double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (dt >= seconds) break;
            }
            iter++;

            // Alternate between COL and ROW views every 18..35 steps!
            if (iter % 24 == 0) {
                VecMatrix nxt;
                nxt.from_transpose(cur, is_row_view ? &g_tbl_col : &g_tbl_row);
                cur = nxt;
                is_row_view = !is_row_view;
            }

            // Occasionally sync back to global best if drifted too far
            int gb = g_best_ones.load(std::memory_order_relaxed);
            if (stagn > 120 || cur.ones < gb - 3) {
                std::lock_guard<std::mutex> lk(g_mtx);
                cur = g_best;
                is_row_view = false;
                if (rng.randint(2) == 0) {
                    VecMatrix nxt;
                    nxt.from_transpose(cur, &g_tbl_row);
                    cur = nxt;
                    is_row_view = true;
                }
                stagn = 0;
                // Apply a controlled ruin-and-recreate kick (delete 3..4 vectors and greedily refill)
                if (tid % 2 == 1) {
                    int kick_k = 3;
                    int idxs[4];
                    pick_subset_biased(cur, kick_k, idxs, rng, true);
                    int old_s = 0;
                    for (int i = 0; i < kick_k; ++i) old_s += __builtin_popcount(cur.vec[idxs[i]]);
                    int avg_w = cur.ones / cur.cols;
                    int min_w = std::max(1, avg_w - 2);
                    exact_repack_k(cur, idxs, kick_k, min_w, std::max(0, old_s - 2), rng);
                }
                continue;
            }

            int r = rng.randint(100);
            int k = (r < 10) ? 1 : (r < 68 ? 2 : 3);
            int idxs[4];
            pick_subset_biased(cur, k, idxs, rng, true);
            int old_sum = 0;
            int min_old = 999;
            for (int i = 0; i < k; ++i) {
                int w = __builtin_popcount(cur.vec[idxs[i]]);
                old_sum += w;
                min_old = std::min(min_old, w);
            }
            int avg_w = cur.ones / cur.cols;
            int min_w = std::max(1, std::min(min_old, avg_w) - 1);
            // Allow -1 kick with 6% probability when stagnating
            int min_accept = old_sum;
            if (stagn > 30 && rng.randint(100) < 8 && cur.ones >= gb - 1) {
                min_accept = std::max(0, old_sum - 1);
            }

            int prev_ones = cur.ones;
            bool ok = exact_repack_k(cur, idxs, k, min_w, min_accept, rng);
            if (ok && cur.ones > prev_ones) {
                stagn = 0;
                maybe_record(cur, is_row_view);
            } else {
                stagn++;
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[ALT-LNS] Done (" << m << "," << n << "): " << initial.ones
              << " -> " << g_best.ones << " in " << dt << "s.\n" << std::flush;
    return 0;
}
