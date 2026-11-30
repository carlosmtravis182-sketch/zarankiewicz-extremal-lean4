# How to Independently Verify These Zarankiewicz $Z(m, n, 3, 3)$ Proofs

This package is **100% self-contained**: zero Mathlib, zero external Lean packages, zero `sorry`, zero `native_decide`, and zero hardcoded paths.

## Option 1 — Full Local Verification (1 Command, macOS / Linux)

Unzip the archive, open a terminal inside `zarankiewicz-extremal-lean4/`, and run:

```bash
chmod +x verify_external.sh
./verify_external.sh
```

This automatically verifies:
1. **SHA-256 integrity** of all 22 explicit $K_{3,3}$-free witness matrices (`witnesses/SHA256SUMS.txt`).
2. **Pillar 1 (C++):** Compiles `src/verify_bruteforce.cpp` and exhaustively inspects every $\binom{m}{3}\binom{n}{3}$ $3 \times 3$ submatrix of all 22 witnesses.
3. **Pillar 2 (Python):** Runs pure-stdlib dual row-triple and column-triple bitmask checks (`scripts/verify_witness.py`).
4. **Pillar 3 (Lean 4.36.0):** Runs `lake build -j 2` on all **34 Lean modules** (22 LB witnesses + 14 tightened UB certificates + 8 exact $Z_{2,3}$ theorems + 16 general theorems), replays all compiled proofs with `lake env leanchecker ZarankiewiczFrontier`, and audits all **52 `#print axioms` checks**.

*(If Lean 4 is not installed yet, install `elan` once with `curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh`; `lean-toolchain` automatically selects `leanprover/lean4:v4.36.0`.)*

## Option 2 — Instant Browser Verification (No Installation Required)

1. Open [https://live.lean-lang.org/](https://live.lean-lang.org/).
2. Copy and paste `lean/VerifyZ15_22_Minimal.lean` (proving $Z(15, 22, 3, 3) \ge 150$) or `lean/VerifyOnlineDemo.lean` (proving $Z(12, 17) \ge 103$, $Z(15, 22) \ge 150$, $Z(16, 22) \ge 158$).
3. Click the `#print axioms` line at the bottom to inspect the Lean Infoview output.

## Option 3 — Automatic Cloud Verification on GitHub

Push this folder to any GitHub repository: `.github/workflows/verify.yml` automatically runs Lean 4.36.0 `lake build`, `leanchecker`, `#print axioms`, C++ brute-force, Python dual check, and `sha256sum -c` on GitHub's own Ubuntu runners.
