#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

// Exact bitset-propagating column-packing solver for Z(12, 17, 3, 3) (and general m <= 12).
// Represents columns as bitmasks of length m = 12.
// Precomputes bitsets over all C(12,6)=924 (plus C(12,7)=792 if needed) column masks.
// Whenever a row-triple hits count == 2, instantly masks out all live columns containing that triple!

struct Bitset {
    static constexpr int W = 32; // up to 2048 masks (924 + 792 = 1716 fits!)
    uint64_t w[W];
    void clear() { std::memset(w, 0, sizeof(w)); }
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    void and_not(const Bitset& o, int nwords) {
        for (int i = 0; i < nwords; ++i) w[i] &= ~o.w[i];
    }
    int popcount(int nwords) const {
        int s = 0;
        for (int i = 0; i < nwords; ++i) s += __builtin_popcountll(w[i]);
        return s;
    }
    int popcount_and(const Bitset& o, int nwords) const {
        int s = 0;
        for (int i = 0; i < nwords; ++i) s += __builtin_popcountll(w[i] & o.w[i]);
        return s;
    }
    int first_bit(int nwords) const {
        for (int i = 0; i < nwords; ++i) {
            if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        }
        return -1;
    }
};

struct Solver12 {
    static constexpr int M = 12;
    static constexpr int NT = 220; // C(12, 3)

    int n_cols;
    int dmin;
    std::vector<int> col_weights; // fixed non-increasing column degree sequence, length n_cols

    // Mask universe for weights 6, 7, 8
    std::vector<uint16_t> masks;
    std::vector<uint8_t> mask_w;
    int nmasks = 0, nwords = 0;
    int w_start[13], w_end[13];

    // Triple indexing
    int triple_id[12][12][12];
    std::vector<std::vector<uint8_t>> mask_triples;
    Bitset triple_masks[NT];
    Bitset row_masks[M];
    Bitset weight_masks[13];

    // Search state
    uint64_t nodes = 0;
    uint64_t node_limit = 0;
    bool aborted = false;
    bool found = false;
    std::vector<uint16_t> sol;

    void init(int n_cols_, int dmin_, const std::vector<int>& weights) {
        n_cols = n_cols_;
        dmin = dmin_;
        col_weights = weights;

        int tid = 0;
        std::memset(triple_id, -1, sizeof(triple_id));
        for (int i = 0; i < M; ++i)
            for (int j = i + 1; j < M; ++j)
                for (int k = j + 1; k < M; ++k)
                    triple_id[i][j][k] = tid++;

        // Collect all masks whose weight appears in col_weights (sorted descending within each weight)
        bool need_w[13] = {};
        for (int w : col_weights) need_w[w] = true;

        masks.clear();
        mask_w.clear();
        for (int w = 0; w <= 12; ++w) { w_start[w] = w_end[w] = 0; weight_masks[w].clear(); }
        for (int w = 12; w >= 0; --w) {
            if (!need_w[w]) continue;
            w_start[w] = (int)masks.size();
            for (int m = (1 << M) - 1; m >= 0; --m) {
                if (__builtin_popcount(m) == w) {
                    masks.push_back((uint16_t)m);
                    mask_w.push_back((uint8_t)w);
                }
            }
            w_end[w] = (int)masks.size();
        }
        nmasks = (int)masks.size();
        nwords = (nmasks + 63) / 64;

        for (int t = 0; t < NT; ++t) triple_masks[t].clear();
        for (int r = 0; r < M; ++r) row_masks[r].clear();
        mask_triples.assign(nmasks, {});

        for (int idx = 0; idx < nmasks; ++idx) {
            uint16_t m = masks[idx];
            weight_masks[mask_w[idx]].set(idx);
            int bits[12], nb = 0;
            for (int r = 0; r < M; ++r) {
                if (m & (1u << r)) {
                    bits[nb++] = r;
                    row_masks[r].set(idx);
                }
            }
            for (int a = 0; a < nb; ++a)
                for (int b = a + 1; b < nb; ++b)
                    for (int c = b + 1; c < nb; ++c) {
                        int t = triple_id[bits[a]][bits[b]][bits[c]];
                        mask_triples[idx].push_back((uint8_t)t);
                        triple_masks[t].set(idx);
                    }
        }
    }

    // Generate canonical next masks for weight w given row equivalence classes (descending bit indices)
    void gen_canon(int w, const std::vector<std::vector<int>>& classes, int ci, int rem, uint16_t cur,
                   const uint8_t* tcnt, uint16_t prev_same_w, bool has_prev, std::vector<int>& out_ids) {
        if (rem == 0) {
            if (has_prev && cur >= prev_same_w) return;
            // Find index in masks[w_start[w]..w_end[w]) via binary search (descending)
            int lo = w_start[w], hi = w_end[w];
            while (lo < hi) {
                int mid = (lo + hi) >> 1;
                if (masks[mid] > cur) lo = mid + 1;
                else hi = mid;
            }
            if (lo < w_end[w] && masks[lo] == cur) {
                // Check triple counts
                for (uint8_t t : mask_triples[lo]) if (tcnt[t] >= 2) return;
                out_ids.push_back(lo);
            }
            return;
        }
        if (ci == (int)classes.size()) return;
        int avail = 0;
        for (int j = ci; j < (int)classes.size(); ++j) avail += (int)classes[j].size();
        if (avail < rem) return;

        const auto& cl = classes[ci];
        int max_k = std::min((int)cl.size(), rem);
        uint16_t add = 0;
        for (int k = 0; k <= max_k; ++k) {
            if (k > 0) add |= (uint16_t)(1u << cl[k - 1]);
            gen_canon(w, classes, ci + 1, rem - k, (uint16_t)(cur | add), tcnt, prev_same_w, has_prev, out_ids);
        }
    }

    std::vector<uint16_t> placed;

    void dfs(int idx, const std::array<uint8_t, NT>& tcnt, const std::array<uint8_t, M>& rdeg,
             const Bitset& live, int last_id, const std::vector<std::vector<int>>& row_classes) {
        if (found || aborted) return;
        nodes++;
        if (node_limit > 0 && nodes >= node_limit) { aborted = true; return; }

        int rem = n_cols - idx;
        if (rem == 0) {
            for (int r = 0; r < M; ++r) if (rdeg[r] < dmin) return;
            found = true;
            sol = placed;
            return;
        }

        // Check row degree deficits and remaining capacity in live
        int w_cur = col_weights[idx];
        int rem_ones = 0;
        for (int j = idx; j < n_cols; ++j) rem_ones += col_weights[j];

        int total_def = 0;
        int best_mrv_row = -1;
        int best_mrv_slack = 1000000;

        bool trivial = ((int)row_classes.size() == M);

        for (int r = 0; r < M; ++r) {
            int need = dmin - (int)rdeg[r];
            if (need > 0) {
                if (need > rem) return;
                total_def += need;
                if (trivial) {
                    int avail_r = live.popcount_and(row_masks[r], nwords);
                    if (avail_r < need) return;
                    int slack = avail_r - need;
                    if (slack < best_mrv_slack) {
                        best_mrv_slack = slack;
                        best_mrv_row = r;
                    }
                }
            }
        }
        if (total_def > rem_ones) return;

        // Triple capacity check: remaining sum C(w_j, 3) <= sum_t (2 - tcnt[t])
        int rem_trip_need = 0;
        for (int j = idx; j < n_cols; ++j) {
            int wj = col_weights[j];
            rem_trip_need += wj * (wj - 1) * (wj - 2) / 6;
        }
        int trip_cap = 0;
        for (int t = 0; t < NT; ++t) trip_cap += (2 - (int)tcnt[t]);
        if (rem_trip_need > trip_cap) return;

        if (!trivial) {
            bool same_w = (idx > 0 && col_weights[idx] == col_weights[idx - 1]);
            uint16_t prev_m = same_w ? placed[idx - 1] : 0;
            std::vector<int> cands;
            gen_canon(w_cur, row_classes, 0, w_cur, 0, tcnt.data(), prev_m, same_w, cands);
            for (int mid : cands) {
                if (!live.test(mid)) continue;
                uint16_t m = masks[mid];
                auto ntcnt = tcnt;
                auto nrdeg = rdeg;
                Bitset nlive = live;
                for (uint8_t t : mask_triples[mid]) {
                    ntcnt[t]++;
                    if (ntcnt[t] == 2) nlive.and_not(triple_masks[t], nwords);
                }
                for (int r = 0; r < M; ++r) if (m & (1u << r)) nrdeg[r]++;
                nlive.reset(mid);

                std::vector<std::vector<int>> nclasses;
                for (const auto& cl : row_classes) {
                    std::vector<int> ones, zeros;
                    for (int r : cl) {
                        if (m & (1u << r)) ones.push_back(r);
                        else zeros.push_back(r);
                    }
                    if (!ones.empty()) nclasses.push_back(std::move(ones));
                    if (!zeros.empty()) nclasses.push_back(std::move(zeros));
                }
                // If transitioning to trivial classes and remaining columns all have same weight w_next,
                // we can drop all masks >= mid if w_next == w_cur!
                if ((int)nclasses.size() == M && idx + 1 < n_cols && col_weights[idx + 1] == w_cur) {
                    for (int k = w_start[w_cur]; k <= mid; ++k) nlive.reset(k);
                }
                placed[idx] = m;
                dfs(idx + 1, ntcnt, nrdeg, nlive, mid, nclasses);
                if (found || aborted) return;
            }
        } else {
            // Trivial row classes: ALL remaining columns have weight w_cur (if all remaining weights equal,
            // we can pick the most constrained row best_mrv_row and branch on which live column covers it!)
            // Wait: if all remaining weights == w_cur, order of remaining columns doesn't matter!
            // So we can branch on `best_mrv_row` (a row that NEEDS >= 1 more 1-entry)!
            bool all_same_w = (col_weights[idx] == col_weights[n_cols - 1]);
            Bitset cand = live;
            // Restrict to weight w_cur
            for (int i = 0; i < nwords; ++i) cand.w[i] &= weight_masks[w_cur].w[i];

            if (cand.popcount(nwords) < rem && all_same_w) return;

            if (all_same_w && best_mrv_row >= 0) {
                // Any valid completion MUST pick at least one live mask covering best_mrv_row!
                // Pick the first such mask m_k, and in subsequent iterations exclude m_k from nlive!
                Bitset row_cands = cand;
                for (int i = 0; i < nwords; ++i) row_cands.w[i] &= row_masks[best_mrv_row].w[i];
                int need_r = dmin - (int)rdeg[best_mrv_row];
                int avail_r = row_cands.popcount(nwords);
                if (avail_r < need_r) return;

                Bitset cur_live = live;
                int tried = 0;
                for (int wi = 0; wi < nwords; ++wi) {
                    uint64_t bits = row_cands.w[wi];
                    while (bits) {
                        int b = __builtin_ctzll(bits);
                        bits &= bits - 1;
                        int mid = (wi << 6) + b;
                        // If we skip mid, there are (avail_r - 1 - tried) left; must be >= need_r - 1 to still be worth branching?
                        // Actually, while (avail_r - tried >= need_r), we branch on picking mid!
                        if (avail_r - tried < need_r) return;
                        tried++;

                        uint16_t m = masks[mid];
                        auto ntcnt = tcnt;
                        auto nrdeg = rdeg;
                        Bitset nlive = cur_live;
                        nlive.reset(mid);
                        for (uint8_t t : mask_triples[mid]) {
                            ntcnt[t]++;
                            if (ntcnt[t] == 2) nlive.and_not(triple_masks[t], nwords);
                        }
                        for (int r = 0; r < M; ++r) if (m & (1u << r)) nrdeg[r]++;

                        placed[idx] = m;
                        dfs(idx + 1, ntcnt, nrdeg, nlive, mid, row_classes);
                        if (found || aborted) return;

                        // Exclude mid permanently for the remaining branches at this node!
                        cur_live.reset(mid);
                    }
                }
            } else {
                // Standard lexicographic order on weight w_cur
                int start_id = (idx > 0 && col_weights[idx] == col_weights[idx - 1]) ? (last_id + 1) : w_start[w_cur];
                Bitset cur_live = live;
                for (int mid = start_id; mid < w_end[w_cur]; ++mid) {
                    if (!cur_live.test(mid)) continue;
                    uint16_t m = masks[mid];
                    auto ntcnt = tcnt;
                    auto nrdeg = rdeg;
                    Bitset nlive = cur_live;
                    nlive.reset(mid);
                    for (uint8_t t : mask_triples[mid]) {
                        ntcnt[t]++;
                        if (ntcnt[t] == 2) nlive.and_not(triple_masks[t], nwords);
                    }
                    for (int r = 0; r < M; ++r) if (m & (1u << r)) nrdeg[r]++;
                    placed[idx] = m;
                    dfs(idx + 1, ntcnt, nrdeg, nlive, mid, row_classes);
                    if (found || aborted) return;
                    if (all_same_w) cur_live.reset(mid);
                }
            }
        }
    }

    bool solve(uint64_t limit) {
        nodes = 0; node_limit = limit; aborted = false; found = false;
        placed.assign(n_cols, 0);
        std::array<uint8_t, NT> tcnt{};
        std::array<uint8_t, M> rdeg{};
        Bitset live;
        live.clear();
        for (int i = 0; i < nmasks; ++i) live.set(i);
        std::vector<std::vector<int>> init_classes(1);
        for (int r = M - 1; r >= 0; --r) init_classes[0].push_back(r);
        dfs(0, tcnt, rdeg, live, -1, init_classes);
        return found;
    }
};

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: " << argv[0] << " mode(103|104B|104A) dmin node_limit\n";
        return 1;
    }
    std::string mode = argv[1];
    int dmin = std::stoi(argv[2]);
    uint64_t limit = std::stoull(argv[3]);

    std::vector<int> w;
    if (mode == "103") {
        w = {7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6};
    } else if (mode == "104B") {
        w = {8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6};
    } else if (mode == "104A") {
        w = {7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6};
    } else {
        std::cerr << "Unknown mode\n"; return 1;
    }

    auto t0 = std::chrono::steady_clock::now();
    Solver12 S;
    S.init((int)w.size(), dmin, w);
    bool ok = S.solve(limit);
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (ok) {
        std::cout << "SAT mode=" << mode << " nodes=" << S.nodes << " sec=" << sec << "\n";
    } else if (S.aborted) {
        std::cout << "ABORTED mode=" << mode << " nodes=" << S.nodes << " sec=" << sec << " rate=" << (S.nodes / std::max(sec, 1e-6)) << "/s\n";
    } else {
        std::cout << "UNSAT mode=" << mode << " nodes=" << S.nodes << " sec=" << sec << "\n";
    }
    return 0;
}
