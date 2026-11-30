#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>

// Ultra-fast K_{2,3}-free bipartite graph solver:
//   Mode 1: "lb"    a b target [ms]                              -> local search for K_{2,3}-free witness
//   Mode 2: "exact" a b target dmin cmin [cmax] [node_limit]     -> exact branch-and-bound refutation / witness finder
//                                                                   with row/column-degree bounds and
//                                                                   column-partition symmetry breaking.

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    uint64_t next() {
        uint64_t x = s;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        return s = x;
    }
    int randint(int n) { return (int)(next() % (uint64_t)n); }
    double uniform() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

static inline int c3(int x) { return x < 3 ? 0 : x * (x - 1) * (x - 2) / 6; }

// Count K_{2,3} violations in an a x b matrix stored as row bitmasks (bits 0..b-1)
static int64_t total_k23(const std::vector<uint32_t>& rows) {
    int a = (int)rows.size();
    int64_t v = 0;
    for (int i = 0; i < a; ++i) {
        for (int j = i + 1; j < a; ++j) {
            int k = __builtin_popcount(rows[i] & rows[j]);
            if (k >= 3) v += c3(k);
        }
    }
    return v;
}

// Fast tabu + breakout local search for K_{2,3}-free a x b matrix with E ones
static bool search_k23(int a, int b, int E, int ms_limit, uint64_t seed, std::vector<uint32_t>& out_rows) {
    auto t0 = std::chrono::steady_clock::now();
    Rng rng(seed);
    std::vector<uint32_t> row(a, 0);
    std::vector<int> rdeg(a, 0), cdeg(b, 0);

    // Initialize balanced random matrix with E ones
    int rem = E;
    std::vector<int> cells(a * b);
    std::iota(cells.begin(), cells.end(), 0);
    for (int i = (int)cells.size() - 1; i > 0; --i) {
        int j = rng.randint(i + 1);
        std::swap(cells[i], cells[j]);
    }
    for (int k = 0; k < rem; ++k) {
        int r = cells[k] / b, c = cells[k] % b;
        row[r] |= (1u << c);
        rdeg[r]++;
        cdeg[c]++;
    }

    int64_t viol = total_k23(row);
    if (viol == 0) { out_rows = row; return true; }

    std::vector<int> tabu_in(a * b, 0), tabu_out(a * b, 0);
    std::vector<int> conf;
    conf.reserve(E);
    int64_t best_v = viol;
    int stag = 0;

    for (int iter = 1; ; ++iter) {
        if ((iter & 255) == 0) {
            auto now = std::chrono::steady_clock::now();
            if (std::chrono::duration_cast<std::chrono::milliseconds>(now - t0).count() >= ms_limit)
                return false;
        }
        // Collect conflicting 1-entries
        conf.clear();
        std::vector<uint32_t> bad_mask(a, 0);
        for (int i = 0; i < a; ++i) {
            for (int j = i + 1; j < a; ++j) {
                uint32_t m = row[i] & row[j];
                if (__builtin_popcount(m) >= 3) {
                    bad_mask[i] |= m;
                    bad_mask[j] |= m;
                }
            }
        }
        for (int r = 0; r < a; ++r) {
            uint32_t m = bad_mask[r];
            while (m) {
                int c = __builtin_ctz(m);
                m &= m - 1;
                conf.push_back(r * b + c);
            }
        }
        if (conf.empty()) { out_rows = row; return true; }

        int best_o = -1, best_i = -1;
        double best_sc = 1e18;
        int nconf = (int)conf.size();
        int nsamp = std::min(nconf, (viol <= 6) ? nconf : 12);

        for (int s = 0; s < nsamp; ++s) {
            int oi = (nsamp == nconf) ? conf[s] : conf[rng.randint(nconf)];
            int ro = oi / b, co = oi % b;
            bool tab_o = (iter < tabu_out[oi]);

            // Delta removing (ro, co)
            int64_t d_rem = 0;
            uint32_t bito = 1u << co;
            for (int r2 = 0; r2 < a; ++r2) {
                if (r2 == ro || !(row[r2] & bito)) continue;
                int k = __builtin_popcount(row[ro] & row[r2]);
                if (k >= 3) d_rem -= (k - 1) * (k - 2) / 2;
            }
            row[ro] ^= bito;
            rdeg[ro]--; cdeg[co]--;

            for (int ri = 0; ri < a; ++ri) {
                uint32_t zm = (~row[ri]) & ((1u << b) - 1u);
                while (zm) {
                    int ci = __builtin_ctz(zm);
                    zm &= zm - 1;
                    int ii = ri * b + ci;
                    if (ii == oi) continue;

                    uint32_t biti = 1u << ci;
                    int64_t d_add = 0;
                    for (int r2 = 0; r2 < a; ++r2) {
                        if (r2 == ri || !(row[r2] & biti)) continue;
                        int k = __builtin_popcount(row[ri] & row[r2]);
                        if (k >= 2) d_add += k * (k - 1) / 2;
                    }
                    int64_t nv = viol + d_rem + d_add;
                    if (nv == 0) {
                        row[ri] |= biti;
                        out_rows = row;
                        return true;
                    }
                    bool tab = tab_o || (iter < tabu_in[ii]);
                    if (tab && nv >= best_v) continue;
                    double sc = (double)(d_rem + d_add) + 0.05 * ((rdeg[ri] - rdeg[ro]) + (cdeg[ci] - cdeg[co])) + rng.uniform() * 1e-4;
                    if (sc < best_sc) {
                        best_sc = sc;
                        best_o = oi;
                        best_i = ii;
                    }
                }
            }
            row[ro] ^= bito;
            rdeg[ro]++; cdeg[co]++;
        }

        if (best_o == -1) {
            best_o = conf[rng.randint(nconf)];
            int ri = rng.randint(a), ci = rng.randint(b);
            while (row[ri] & (1u << ci)) { ri = rng.randint(a); ci = rng.randint(b); }
            best_i = ri * b + ci;
        }
        int ro = best_o / b, co = best_o % b;
        int ri = best_i / b, ci = best_i % b;
        // Apply swap and recompute exact viol incrementally
        uint32_t bito = 1u << co;
        for (int r2 = 0; r2 < a; ++r2) {
            if (r2 == ro || !(row[r2] & bito)) continue;
            int k = __builtin_popcount(row[ro] & row[r2]);
            if (k >= 3) viol -= (k - 1) * (k - 2) / 2;
        }
        row[ro] ^= bito; rdeg[ro]--; cdeg[co]--;

        uint32_t biti = 1u << ci;
        for (int r2 = 0; r2 < a; ++r2) {
            if (r2 == ri || !(row[r2] & biti)) continue;
            int k = __builtin_popcount(row[ri] & row[r2]);
            if (k >= 2) viol += k * (k - 1) / 2;
        }
        row[ri] |= biti; rdeg[ri]++; cdeg[ci]++;

        int ten = 4 + rng.randint(7);
        tabu_in[best_o] = iter + ten;
        tabu_out[best_i] = iter + ten;

        if (viol < best_v) { best_v = viol; stag = 0; }
        else if (++stag > 250) {
            // Kick: random 3 swaps
            for (int k = 0; k < 3; ++k) {
                int r1 = rng.randint(a);
                if (!row[r1]) continue;
                int c1 = rng.randint(b);
                while (!(row[r1] & (1u << c1))) c1 = rng.randint(b);
                int r2 = rng.randint(a), c2 = rng.randint(b);
                while (row[r2] & (1u << c2)) { r2 = rng.randint(a); c2 = rng.randint(b); }
                row[r1] ^= (1u << c1); rdeg[r1]--; cdeg[c1]--;
                row[r2] |= (1u << c2); rdeg[r2]++; cdeg[c2]++;
            }
            viol = total_k23(row);
            stag = 0;
        }
    }
}

// Exact Branch-and-Bound solver for K_{2,3}-free a x b matrix with E ones.
// Uses:
// 1. Precomputed exact/upper Z23 table (for minimum row degree dmin and suffix pruning!)
// 2. Non-increasing row degrees d_0 >= d_1 >= ... >= d_{a-1} >= dmin
// 3. Column-partition symmetry breaking (equivalence classes of identical column histories!)
// 4. Bitset/triple-collision fast check (every pair of rows has popcount(r_i & r_j) <= 2)
// 5. Column-degree upper bound: sum_{c} C(c_c, 2) <= 2 * C(a, 2) and remaining column capacities!

struct ExactZ23 {
    int a, b, E;
    int dmin, cmin, cmax;
    int max_row_deg;
    uint64_t nodes = 0;
    uint64_t node_limit = 0;
    bool aborted = false;
    bool found = false;
    std::vector<uint32_t> solution;

    // Precomputed masks of weight w in 0..b
    std::vector<std::vector<uint32_t>> masks_by_w;
    // Current partial matrix
    std::vector<uint32_t> cur_rows;
    std::vector<int> cur_w;
    std::vector<int> cdeg;

    // Track triple budget: total remaining C(d_r, 3) cannot exceed remaining unused triples out of C(b, 3)!
    int rem_triples;
    // Also track for each column pair (c1, c2) how many rows already contain both? Not needed for K_{2,3},
    // because K_{2,3} forbids any 3-subset of columns from appearing in >=2 rows!
    // Even better: for each row r already placed, any future row mask M must satisfy popcount(M & cur_rows[r]) <= 2.

    // Minimum possible sum_{i=0..r-1} C(d_i, 3) for r rows summing to s with each d_i >= 0
    static int min_triples_sum(int r, int s) {
        if (r == 0) return (s == 0) ? 0 : 1000000;
        int q = s / r, rem = s % r;
        return rem * c3(q + 1) + (r - rem) * c3(q);
    }

    // Minimum possible sum_{c=0..b-1} C(cdeg[c] + add[c], 2) given total add = remE and each add[c] <= rem_rows
    int min_final_col_pairs(int rem_rows, int remE) const {
        // Greedy water-filling on cdeg[0..b-1]: always increment smallest cdeg[c] < cdeg_orig + rem_rows
        int tmp[24];
        for (int c = 0; c < b; ++c) tmp[c] = cdeg[c];
        int left = remE;
        while (left > 0) {
            int best_c = -1, best_v = 1000000;
            for (int c = 0; c < b; ++c) {
                if (tmp[c] < cdeg[c] + rem_rows && tmp[c] < best_v) {
                    best_v = tmp[c];
                    best_c = c;
                }
            }
            if (best_c < 0) return 1000000;
            tmp[best_c]++;
            left--;
        }
        int tot = 0;
        for (int c = 0; c < b; ++c) {
            if (tmp[c] < cmin) return 1000000; // actually water-filling maximizes minimum, so if min < cmin impossible!
            tot += tmp[c] * (tmp[c] - 1) / 2;
        }
        return tot;
    }

    // Generate valid masks of weight w at row index `idx`, exploiting column equivalence classes!
    // Columns with identical history (same bits in rows 0..idx-1) are interchangeable, so inside each
    // equivalence class we ONLY pick a prefix of columns!
    // Furthermore, if idx > 0 and w == cur_w[idx - 1], we enforce mask < cur_rows[idx - 1] (no duplicates possible for w>=3).
    void gen_canon_masks(int idx, int w, int remE,
                         const std::vector<std::vector<int>>& classes,
                         int cls_i, int rem_w, uint32_t cur_m,
                         std::vector<uint32_t>& out) {
        if (rem_w == 0) {
            // Check K_{2,3} against all previous rows (already pruned incrementally, verify final)
            if (idx > 0 && w == cur_w[idx - 1]) {
                if (w >= 3 && cur_m >= cur_rows[idx - 1]) return;
                if (w < 3 && cur_m > cur_rows[idx - 1]) return;
            }
            for (int r = 0; r < idx; ++r) {
                if (__builtin_popcount(cur_m & cur_rows[r]) >= 3) return;
            }
            out.push_back(cur_m);
            return;
        }
        if (cls_i == (int)classes.size()) return;
        // Count remaining cols from cls_i onward
        int avail = 0;
        for (int j = cls_i; j < (int)classes.size(); ++j) avail += (int)classes[j].size();
        if (avail < rem_w) return;

        const auto& cl = classes[cls_i];
        int sz = (int)cl.size();
        int max_take = std::min(sz, rem_w);
        // Take k = 0..max_take from the FRONT of equivalence class `cl`!
        // Since all columns in `cl` have identical current cdeg, if cdeg[cl[0]] == cmax we can ONLY take k = 0!
        if (cdeg[cl[0]] >= cmax) max_take = 0;
        uint32_t add = 0;
        for (int k = 0; k <= max_take; ++k) {
            if (k > 0) add |= (1u << cl[k - 1]);
            uint32_t nm = cur_m | add;
            // Incremental K_{2,3} check: if already >=3 overlap with any prev row, adding more bits only increases overlap!
            bool ok = true;
            for (int r = 0; r < idx; ++r) {
                if (__builtin_popcount(nm & cur_rows[r]) >= 3) { ok = false; break; }
            }
            if (!ok) break; // larger k in same class only adds more bits to nm!
            gen_canon_masks(idx, w, remE, classes, cls_i + 1, rem_w - k, nm, out);
        }
    }

    // Compute exact remaining capacity of valid rows (independent set / greedy upper bound)
    void dfs(int idx, int remE, int prev_w, int used_triples,
             const std::vector<std::vector<int>>& col_classes,
             const std::vector<uint32_t>& cand_pool) {
        if (found || aborted) return;
        nodes++;
        if (node_limit > 0 && nodes >= node_limit) { aborted = true; return; }

        int rem_rows = a - idx;
        if (rem_rows == 0) {
            if (remE == 0) {
                found = true;
                solution = cur_rows;
            }
            return;
        }

        // Feasibility bounds on remaining weight sum remE
        if (remE < rem_rows * dmin) return;
        if (remE > rem_rows * prev_w) return;

        // Triple budget bound
        int max_triples = b * (b - 1) * (b - 2) / 6;
        if (used_triples + min_triples_sum(rem_rows, remE) > max_triples) return;

        // Column minimum-degree deficit and maximum-degree surplus bounds
        int deficit = 0;
        int cap = 0;
        for (int c = 0; c < b; ++c) {
            if (cdeg[c] > cmax) return;
            if (cdeg[c] < cmin) {
                if (cdeg[c] + rem_rows < cmin) return;
                deficit += (cmin - cdeg[c]);
            }
            cap += std::min(rem_rows, cmax - cdeg[c]);
        }
        if (deficit > remE || cap < remE) return;

        // Pair-count KST bound on columns: sum_c C(final_cdeg[c], 2) <= 2 * C(a, 2)
        if (min_final_col_pairs(rem_rows, remE) > a * (a - 1)) return;

        // Determine valid weights w for row `idx`:
        // w <= prev_w, w >= ceil(remE / rem_rows), and remE - w >= (rem_rows - 1) * dmin
        int w_lo = (remE + rem_rows - 1) / rem_rows;
        if (w_lo < dmin) w_lo = dmin;
        int w_hi = std::min(prev_w, remE - (rem_rows - 1) * dmin);

        // If column classes are mostly split (size 1), use fast candidate pool filtering!
        bool trivial_classes = ((int)col_classes.size() == b);

        // Try weights from w_hi down to w_lo (heaviest rows first gives strongest pruning!)
        for (int w = w_hi; w >= w_lo; --w) {
            int nt = used_triples + c3(w);
            if (nt + min_triples_sum(rem_rows - 1, remE - w) > max_triples) continue;

            if (!trivial_classes) {
                std::vector<uint32_t> cands;
                gen_canon_masks(idx, w, remE, col_classes, 0, w, 0, cands);
                for (uint32_t m : cands) {
                    // Refine column equivalence classes
                    std::vector<std::vector<int>> next_classes;
                    next_classes.reserve(col_classes.size() + 4);
                    for (const auto& cl : col_classes) {
                        std::vector<int> ones, zeros;
                        for (int c : cl) {
                            if (m & (1u << c)) ones.push_back(c);
                            else zeros.push_back(c);
                        }
                        if (!ones.empty()) next_classes.push_back(std::move(ones));
                        if (!zeros.empty()) next_classes.push_back(std::move(zeros));
                    }

                    cur_rows[idx] = m;
                    cur_w[idx] = w;
                    for (int c = 0; c < b; ++c) if (m & (1u << c)) cdeg[c]++;

                    // Build candidate pool when transitioning to trivial classes
                    std::vector<uint32_t> next_pool;
                    if ((int)next_classes.size() == b) {
                        for (int ww = w; ww >= dmin; --ww) {
                            for (uint32_t cm : masks_by_w[ww]) {
                                if (ww == w) {
                                    if (w >= 3 && cm >= m) continue;
                                    if (w < 3 && cm > m) continue;
                                }
                                bool ok = true;
                                for (int r = 0; r <= idx; ++r) {
                                    if (__builtin_popcount(cm & cur_rows[r]) >= 3) { ok = false; break; }
                                }
                                if (ok) next_pool.push_back(cm);
                            }
                        }
                    }

                    dfs(idx + 1, remE - w, w, nt, next_classes, next_pool);
                    for (int c = 0; c < b; ++c) if (m & (1u << c)) cdeg[c]--;
                    if (found || aborted) return;
                }
            } else {
                // Fast path: filter cand_pool!
                // First count how many compatible masks exist of weight >= dmin, and check upper bound on remaining sum!
                int cnt_avail = 0;
                int max_sum_avail = 0;
                // cand_pool is already sorted by weight descending!
                for (uint32_t cm : cand_pool) {
                    int cw = __builtin_popcount(cm);
                    if (cw > w) continue;
                    if (cw == w && idx > 0 && cur_w[idx - 1] == w && cm >= cur_rows[idx - 1]) continue;
                    if (cnt_avail < rem_rows) max_sum_avail += cw;
                    cnt_avail++;
                }
                if (cnt_avail < rem_rows || max_sum_avail < remE) continue;

                // Branch on masks of weight w in cand_pool
                uint32_t full_col_mask = 0;
                for (int c = 0; c < b; ++c) if (cdeg[c] >= cmax) full_col_mask |= (1u << c);

                for (size_t pi = 0; pi < cand_pool.size(); ++pi) {
                    uint32_t m = cand_pool[pi];
                    int mw = __builtin_popcount(m);
                    if (mw > w) continue;
                    if (mw < w) break;
                    if (m & full_col_mask) continue;
                    if (idx > 0 && cur_w[idx - 1] == w) {
                        if (w >= 3 && m >= cur_rows[idx - 1]) continue;
                        if (w < 3 && m > cur_rows[idx - 1]) continue;
                    }

                    // Filter remaining candidates (start at pi if w < 3 to allow duplicate low-weight rows, else pi + 1)
                    uint32_t next_full_mask = full_col_mask;
                    for (int c = 0; c < b; ++c) if ((m & (1u << c)) && cdeg[c] + 1 >= cmax) next_full_mask |= (1u << c);
                    std::vector<uint32_t> next_pool;
                    next_pool.reserve(cand_pool.size());
                    int ncnt = 0, nmax = 0;
                    size_t q_start = (w < 3) ? pi : (pi + 1);
                    for (size_t qi = q_start; qi < cand_pool.size(); ++qi) {
                        uint32_t cm = cand_pool[qi];
                        if (!(cm & next_full_mask) && __builtin_popcount(cm & m) <= 2) {
                            next_pool.push_back(cm);
                            if (ncnt < rem_rows - 1) nmax += __builtin_popcount(cm);
                            ncnt++;
                        }
                    }
                    if (ncnt < rem_rows - 1 || nmax < remE - w) continue;

                    cur_rows[idx] = m;
                    cur_w[idx] = w;
                    for (int c = 0; c < b; ++c) if (m & (1u << c)) cdeg[c]++;

                    dfs(idx + 1, remE - w, w, nt, col_classes, next_pool);
                    for (int c = 0; c < b; ++c) if (m & (1u << c)) cdeg[c]--;
                    if (found || aborted) return;
                }
            }
        }
    }

    bool solve(int a_, int b_, int E_, int dmin_, int cmin_, int cmax_, uint64_t limit) {
        a = a_; b = b_; E = E_; dmin = dmin_; cmin = cmin_; cmax = cmax_; node_limit = limit;
        nodes = 0; aborted = false; found = false;
        cur_rows.assign(a, 0);
        cur_w.assign(a, 0);
        cdeg.assign(b, 0);
        masks_by_w.assign(b + 1, {});
        for (uint32_t m = 0; m < (1u << b); ++m) {
            masks_by_w[__builtin_popcount(m)].push_back(m);
        }
        // Sort each weight bucket descending so index order == strictly decreasing mask order!
        for (int w = 0; w <= b; ++w) {
            std::sort(masks_by_w[w].rbegin(), masks_by_w[w].rend());
        }
        std::vector<std::vector<int>> init_classes(1);
        for (int c = b - 1; c >= 0; --c) init_classes[0].push_back(c);
        std::vector<uint32_t> empty_pool;
        dfs(0, E, b, 0, init_classes, empty_pool);
        return found;
    }
};

int main(int argc, char** argv) {
    auto usage = [&]() {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " lb a b target [ms]\n"
                  << "  " << argv[0] << " exact a b target dmin cmin [cmax] [node_limit]\n";
    };
    if (argc < 2) {
        usage();
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "lb") {
        if (argc < 5) { usage(); return 1; }
        int a = std::stoi(argv[2]);
        int b = std::stoi(argv[3]);
        int E = std::stoi(argv[4]);
        int ms = (argc >= 6) ? std::stoi(argv[5]) : 200;
        if (a <= 0 || b <= 0 || b > 30 || E < 0 || E > a * b || ms <= 0) {
            std::cerr << "Invalid parameters for lb mode.\n";
            return 1;
        }
        std::vector<uint32_t> sol;
        bool ok = false;
        for (int t = 0; t < 4 && !ok; ++t) {
            ok = search_k23(a, b, E, ms, 1234567ULL + 99991ULL * t + 17ULL * a + 31ULL * b + 7ULL * E, sol);
        }
        if (ok) {
            std::cout << "FOUND " << a << " " << b << " " << E << "\n";
            for (int r = 0; r < a; ++r) {
                for (int c = 0; c < b; ++c) std::cout << ((sol[r] >> c) & 1u);
                std::cout << "\n";
            }
            return 0;
        } else {
            std::cout << "NOT_FOUND " << a << " " << b << " " << E << "\n";
            return 2;
        }
    } else if (mode == "exact") {
        if (argc < 7) { usage(); return 1; }
        int a = std::stoi(argv[2]);
        int b = std::stoi(argv[3]);
        int E = std::stoi(argv[4]);
        int dmin = std::stoi(argv[5]);
        int cmin = std::stoi(argv[6]);
        int cmax = (argc >= 8) ? std::stoi(argv[7]) : a;
        uint64_t limit = (argc >= 9) ? std::stoull(argv[8]) : 50000000ULL;
        if (a <= 0 || b <= 0 || b > 20 || E < 0 || E > a * b || dmin < 0 || cmin < 0 || cmax < cmin) {
            std::cerr << "Invalid parameters for exact mode.\n";
            return 1;
        }
        auto t0 = std::chrono::steady_clock::now();
        ExactZ23 solver;
        bool ok = solver.solve(a, b, E, dmin, cmin, cmax, limit);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (ok) {
            std::cout << "SAT " << a << " " << b << " " << E << " nodes=" << solver.nodes << " sec=" << sec << "\n";
            for (int r = 0; r < a; ++r) {
                for (int c = 0; c < b; ++c) std::cout << ((solver.solution[r] >> c) & 1u);
                std::cout << "\n";
            }
            return 0;
        } else if (solver.aborted) {
            std::cout << "ABORTED " << a << " " << b << " " << E << " nodes=" << solver.nodes << " sec=" << sec << "\n";
            return 3;
        } else {
            std::cout << "UNSAT " << a << " " << b << " " << E << " nodes=" << solver.nodes << " sec=" << sec << "\n";
            return 0;
        }
    }
    return 1;
}
