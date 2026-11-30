# Self-Contained Lean 4.36.0 Kernel-Certified Upper & Lower Bounds for Zarankiewicz Numbers $z(m, n; 3, 3)$

> **Academic Positioning (as of November 30, 2026):**
> - **6 World-Record Upper Bounds** (100% self-contained in the Lean 4.36.0 kernel, zero external solver hypotheses):
>   $z(14,23;3,3) \le 151$, $z(15,21;3,3) \le 149$, $z(15,22;3,3) \le 155$, $z(15,23;3,3) \le 160$, $z(16,22;3,3) \le 163$, and $z(16,23;3,3) \le 168$.
> - **14 Self-Contained Kernel-Verified Upper Bounds** beating the peer-reviewed Table 2 of **Davies–Gill–Horsley (2026)** (*Discrete Mathematics* 349, 114924; `arXiv:2411.18842`) by **$-2$ to $-7$ edges**, including **2 self-contained kernel ties** with external search-dependent bounds: $z(14,22;3,3) \le 146$ and $z(16,21;3,3) \le 157$.
> - **First Complete Constructive Lean 4.36.0 Formalization (`[propext, Quot.sound]`, zero Mathlib)** of all **22 frontier lower-bound witnesses** across $12 \le m \le 16$, $17 \le n \le 23$ (matching all published November 2026 lower bounds; **0 new numerical LB records**), together with independent finite-group orbit constructions.

## Notation Convention

In the accompanying manuscript and tables we use the standard extremal graph theory notation $z(m, n; s, t)$ for the maximum number of ones in an $m \times n$ binary matrix containing no $s \times t$ all-ones submatrix (equivalently, the maximum number of edges in a $K_{s,t}$-free bipartite graph with parts of sizes $m$ and $n$). In the Lean 4 source code and comments (`lean/`), the same quantity is written `Z(m, n, 3, 3)` (and `Z(a, b, 2, 3)` for $z(a, b; 2, 3)$), matching the classical four-argument convention of Guy (1968), Roman (1975), and Collins et al. (2016).

## Main Contributions (State of the Art as of November 30, 2026)

1. **Self-Contained Pure-Combinatorial + Kernel-Certified Upper-Bound Engine (`lean/ZarankiewiczUpper.lean`, `lean/ZarankiewiczZ23Exact.lean`, `lean/ZarankiewiczZ23Cert.lean`, `lean/Z23Certs/`, `lean/ZarankiewiczUpperCerts.lean`):**
   - **3-Level Extremal Hierarchy ($K_{2,2} \to K_{2,3} \to K_{3,3}$):** Formalized Kővári–Sós–Turán double counting, integer quadratic/cubic Jensen convexity, minimum-degree deletion, Culik–Guy–Roman neighborhood splits, degree-filtered Roman double-sum inequalities, and **two-sided Culik–Guy–Roman split-filtered Roman inequalities** (`z33UB_of_roman_row_split_filtered`, ruling out both low and high row degrees via $U + 1 \le d + z(m-1, d; 2, 3) + z(m-1, n - d; 3, 3)$).
   - **Exact $z(a, b; 2, 3)$ Structural & Kernel-Refutation Layer (8 proved $z_{2,3}$ theorems):**
     - `lean/ZarankiewiczZ23Exact.lean`: Pure human-combinatorial proofs (zero search) of $z(12, 12; 2, 3) \le 60$ and $z(13, 12; 2, 3) \le 64$ via the unique $D(11, 4, 2) = 6$ $3 \times 3$ grid decomposition, Pigeonhole Principle, and Inclusion-Exclusion.
     - `lean/ZarankiewiczZ23Cert.lean` + `lean/Z23Certs/Cert_{9_12,12_10,13_10,15_11,13_13,14_13}.lean`: Arbitrary-width zero-`sorry` soundness proof (`z23UB_of_checkZ23`) of a symmetry-breaking + column-degree-pruned exact refutation checker (using algebraic Brian Kernighan `pop2Ok` soundness for arbitrary `b : Nat`, zero lookup tables), yielding pure `rfl` kernel certificates (no `native_decide`) for $z(9, 12; 2, 3) \le 46$, $z(12, 10; 2, 3) \le 53$, $z(13, 10; 2, 3) \le 56$, $z(15, 11; 2, 3) \le 68$, $z(13, 13; 2, 3) \le 68$, and $z(14, 13; 2, 3) \le 72$.
   - Certified by a minimal **436-lemma derivation DAG** (`Z22=46, Z23=212, Z33=178`) directly inside Lean 4.36.0's trusted kernel, achieving **6 world-record upper bounds** as of November 30, 2026 and **14 self-contained upper bounds** improving on the mid-2026 BNL/`dfield` baseline by $-36$ edges total (and beating Davies–Gill–Horsley 2026 Table 2 by $-2$ to $-7$ edges on all 14 cells).

2. **Constructive Lower-Bound Formalization & Independent Search (`lean/Witnesses/`, `src/`, `orbit_seeds/`):**
   - Multi-core C++20 bit-parallel discovery combining **cyclic & generalized finite-group orbit reduction** (mixed-orbit $\mathbb{Z}_k$, Abelian products $\mathbb{Z}_a \times \mathbb{Z}_b$, and Dihedral groups $D_3 \dots D_8$), **Dynamic Triple-Weighting Breakout Local Search**, **Ruin-and-Recreate**, **Exact-Hamiltonian Parallel Tempering SA**, **Two-Tier Elite Pool + Deep Ejection-Chain BFS (`v7`)**, and **Exact $k$-Column & Alternating Row/Column Repacking LNS**.
   - **Honest Literature Attribution (0 new numerical LB records):** While our search improved 21 of the 22 cells relative to the mid-2026 BNL/`dfield`/Saurabh baseline (+75 edges), all 22 resulting lower bounds match values published between 2025 and October 2026 by **Borsik (2025)**, **Norris (`Zenodo 22985558`, Sep 2026)**, **Amaro (`github.com/joaoamaro70/zarankiewicz`, Oct 2026)**, and **Fedorenko (`Zenodo 23637633`, Oct 2026)** (plus **Collins et al., 2016** for $(12, 17)=103$ and **Afrasyab, Aug 2026** for $(16, 17)\ge 132$). Our lower-bound contribution is the **first complete, zero-Mathlib constructive Lean 4.36.0 formalization (`[propext, Quot.sound]`)** of all 22 frontier witnesses and independent finite-group orbit constructions.

## Complete 22-Cell Frontier Table (Status as of November 30, 2026)

| Cell $(m, n)$ | Mid-2026 Baseline LB | Lean 4 LB | Mid-2026 Baseline UB | Lean 4 UB | Gap | Nov 30, 2026 SOTA Status | Witness SHA-256 |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- | :---: |
| $(12, 17)$ | 102 (BNL2026) | **103** | 104 | 104\* | 1 | Closed = 103 (Collins et al. 2016) | `cb6cb82d7ad9` |
| $(13, 19)$ | 118 (Saurabh2026) | **120** | 122 | 122 | 2 | Closed = 120 (Fedorenko, Oct 2026) | `27039ea9a57b` |
| $(13, 20)$ | 120 (ext(13,19)) | **125** | 128 | 128 | 3 | Closed = 125 (Amaro, Oct 2026) | `e88edd8fe8ae` |
| $(13, 21)$ | 127 (BNL2026) | **131** | 134 | **133** | 2 | Closed = 131 (Amaro, Oct 2026); Lean 4 UB 133 | `f660885879da` |
| $(13, 23)$ | 139 (dfield2026) | **140** | 143 | 143 | 3 | Open (LB matches Oct 2026 SOTA) | `572c1cb031b9` |
| $(14, 19)$ | 126 (Saurabh2026) | **128** | 130 | 130 | 2 | Closed = 128 (Choi, Nov 30, 2026) | `7b2c1105d32b` |
| $(14, 20)$ | 128 (dfield2026) | **131** | 137 | **136** | 5 | Open; self-contained Lean 4 UB (-1 vs baseline) | `81c6b0c4ec3c` |
| $(14, 21)$ | 131 (BNL2026) | **136** | 143 | **141** | 5 | Open; self-contained Lean 4 UB (-2 vs baseline) | `37d0faec52ba` |
| $(14, 22)$ | 139 (dfield2026) | **142** | 147 | **146** | 4 | **Ties External UB 146** (Amaro prop., self-contained) | `933499388b9b` |
| $(14, 23)$ | 141 (dfield2026) | **146** | 153 | **151** | 5 | **World Record UB 151** (-1 vs Amaro LP 152; -4 vs dfield 155) | `aafcaff1f9e3` |
| $(15, 19)$ | 134 (dfield2026) | **136** | 139 | 139 | 3 | Open; Choi (Nov 30) propagates UB $\le 137$ | `e33718ef4797` |
| $(15, 20)$ | 138 (BNL2026) | **139** | 146 | **144** | 5 | Open; self-contained Lean 4 UB (-2 vs baseline) | `88f1a9838c3d` |
| $(15, 21)$ | 140 (dfield2026) | **144** | 153 | **149** | 5 | **World Record UB 149** (-1 vs Amaro 150; -5 vs DGH26 154) | `fba31766107e` |
| $(15, 22)$ | 143 (BNL2026) | **150** | 157 | **155** | 5 | **World Record UB 155** (-1 vs Amaro LP 156; -5 vs dfield 160) | `740c71139baa` |
| $(15, 23)$ | 149 (BNL2026) | **156** | 163 | **160** | 4 | **World Record UB 160** (-1 vs Amaro LP 161; -5 vs DGH26 165) | `c568c75e6734` |
| $(16, 17)$ | 132 (Afrasyab2026) | **132** | 133 | 133 | 1 | Closed = 132 (Wei, Nov 26; Davies/Choi, Nov 28–30) | `8d2ecd9d2ed0` |
| $(16, 18)$ | 136 (Saurabh2026) | **137** | 140 | 140 | 3 | Closed = 137 (Wei, Nov 26; Davies/Choi, Nov 28–30) | `814ef318355c` |
| $(16, 19)$ | 138 (ext(16,18)) | **142** | 147 | **146** | 4 | Open; self-contained Lean 4 UB (-1 vs baseline) | `e51c96dd444e` |
| $(16, 20)$ | 146 (BNL2026) | **147** | 155 | **152** | 5 | Open; self-contained Lean 4 UB (-3 vs baseline) | `16b528140bd5` |
| $(16, 21)$ | 148 (dfield2026) | **152** | 162 | **157** | 5 | **Ties External UB 157** (Wei prop. C/nauty; -2 vs Amaro 159) | `be9edf61fd8d` |
| $(16, 22)$ | 150 (dfield2026) | **158** | 167 | **163** | 5 | **World Record UB 163** (-1 vs Wei prop. 164; -6 vs DGH26 169) | `43615aa3ccaa` |
| $(16, 23)$ | 158 (BNL2026) | **163** | 173 | **168** | 5 | **World Record UB 168** (-3 vs Wei/Amaro LP 171; -7 vs DGH26 175) | `038848b9c36f` |

### Transparent Literature Notes

- **Closed Cells (7 of 22 as of Nov 30, 2026):** $(12,17)=103$ (Collins et al., 2016), $(13,19)=120$ (Fedorenko, Oct 25, 2026), $(13,20)=125$ and $(13,21)=131$ (Amaro, Oct 25, 2026), $(14,19)=128$ (Kenny Choi / `debussie`, `Zenodo 24666330`, Nov 30, 2026, propagating $z(15,19;3,3) \le 137$), and $(16,17)=132$, $(16,18)=137$ (Jiuzeng Wei, `Zenodo 24553293`, Nov 26, 2026; confirmed by Jason Davies, `hexagon:2611.01224v1`, Nov 28, 2026, and Choi). Our package provides constructive Lean 4 lower-bound proofs for all 7 closed cells and a self-contained combinatorial UB $z(13,21;3,3) \le 133$.
- **Bibliographic Caveat (Padhi, SSRN 6960039, 2026):** Jaideep Padhi (`SSRN 6960039`, 2026) reports 44 exact values for $m \le 14$ and 31 lower bounds in an abstract whose full PDF was inaccessible during our automated literature audit. Before arXiv submission, $(14,23)$ should be cross-checked directly against Padhi's full PDF.
- **\*Note on $(12,17)$:** Our witness `witnesses/z_12_17_103.txt` independently reconstructs the unique extremal graph of Collins et al. (2016) (row degrees $[8^7, 9^4, 11^1]$, column degrees $[6^{16}, 7^1]$) and certifies $z(12,17;3,3) \ge 103$ in Lean 4.

## Triple-Pillar Verification Protocol

1. **Pillar 1 — Independent C++ 6-Loop Brute-Force Verifier (`src/verify_bruteforce.cpp`):**
   Exhaustively inspects all $\binom{m}{3}\binom{n}{3}$ $3 \times 3$ submatrices and recounts `1`s on all 22 witnesses. Compiles cleanly with `-std=c++20 -O3 -Wall -Wextra -Werror`.
2. **Pillar 2 — Independent Python Pure-Stdlib Dual Verifier (`scripts/verify_witness.py`):**
   Dual verification (row-triple AND column-triple bitmasks) + SHA-256 manifest (`witnesses/SHA256SUMS.txt`).
3. **Pillar 3 — Pure Lean 4.36.0 Kernel Formalization (`lean/`):**
   - Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide` (no `Lean.ofReduceBool`), and **zero compiler warnings**.
   - All **22 LB witness certificates** (`lean/Witnesses/Z_*.lean`) strictly use constructive axioms `[propext, Quot.sound]`.
   - All **14 tightened UB certificates** (`lean/ZarankiewiczUpperCerts.lean`, 436-lemma minimal DAG) strictly use standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
   - Audited together in `lean/ZarankiewiczFrontier.lean` (**52 `#print axioms` checks**) and replayed via `lake env leanchecker ZarankiewiczFrontier` in CI (`.github/workflows/verify.yml`).

## Reproduce the Verification

```bash
# Full portable verification (SHA-256 + C++ + Python + Lake/Lean 4 + leanchecker + #print axioms)
./verify_external.sh

# Or via Python audit script (requires compiled C++ verifier and Lean 4.36.0 on PATH or LEAN_BIN)
python3 scripts/full_audit.py
```

## License

Dual-licensed: **MIT** for all source code, scripts, and Lean 4 formal proofs; **CC-BY-4.0** for witness matrices, orbit seeds, and datasets. See [LICENSE](LICENSE).
