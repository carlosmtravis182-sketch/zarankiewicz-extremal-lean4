#!/usr/bin/env python3
"""Generate pure Lean 4.36.0 kernel-verified modules for all Zarankiewicz LB + UB records."""
import hashlib
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STATUS_FILE = os.path.join(ROOT, "frontier_results.json")
LEAN_DIR = os.path.join(ROOT, "lean")
WIT_LEAN_DIR = os.path.join(LEAN_DIR, "Witnesses")
VERIFY_CPP = os.path.join(ROOT, "verify_bruteforce" + (".exe" if os.name == "nt" else ""))
VERIFY_PY = os.path.join(ROOT, "scripts", "verify_witness.py")


def resolve_witness_path(wpath: str) -> str:
    if os.path.isabs(wpath):
        return wpath
    return os.path.join(ROOT, wpath)


def load_masks(path: str, m: int, n: int):
    raw = open(path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    lines = [ln.strip() for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    assert len(lines) == m
    masks = []
    for ln in lines:
        assert len(ln) == n and set(ln) <= {"0", "1"}
        val = 0
        for c, ch in enumerate(ln):
            if ch == "1":
                val |= (1 << c)
        masks.append(val)
    return masks, lines, sha


def main():
    with open(STATUS_FILE, encoding="utf-8") as sf:
        results = json.load(sf)
    with_witness = [
        v for v in results.values()
        if v.get("witness") and os.path.exists(resolve_witness_path(v["witness"]))
    ]
    with_witness.sort(key=lambda x: (x["m"], x["n"]))

    ub_improved = [v for v in results.values() if v.get("ub_improvement", 0) > 0]
    ub_improved.sort(key=lambda x: (x["m"], x["n"]))

    os.makedirs(WIT_LEAN_DIR, exist_ok=True)
    sha_lines = []
    imports = ["import ZarankiewiczUpperCerts"]
    axiom_checks = []

    for v in with_witness:
        m, n, k = v["m"], v["n"], v["new_lb"]
        prev_lb, src = v["prev_lb"], v["prev_source"]
        ub = v["ub"]
        prev_ub = v.get("prev_ub", ub)
        assert k <= ub, f"CONSISTENCY VIOLATION on ({m},{n}): LB={k} > UB={ub}!"
        wpath = resolve_witness_path(v["witness"])

        # Independent C++ + Python double-check BEFORE emitting Lean code
        r1 = subprocess.run([VERIFY_CPP, wpath, str(m), str(n), str(k)], cwd=ROOT, capture_output=True, text=True)
        assert r1.returncode == 0, f"C++ verify failed on {wpath}: {r1.stderr}"
        r2 = subprocess.run([sys.executable, VERIFY_PY, wpath, str(m), str(n), str(k)], cwd=ROOT, capture_output=True, text=True)
        assert r2.returncode == 0, f"Py verify failed on {wpath}: {r2.stderr}"

        masks, lines, sha = load_masks(wpath, m, n)
        rel_posix = os.path.relpath(wpath, ROOT).replace("\\", "/")
        sha_lines.append(f"{sha}  {rel_posix}")

        mod_name = f"Z_{m}_{n}"
        thm_name = f"zarankiewicz_{m}_{n}_ge_{k}"
        mask_str = ", ".join(str(x) for x in masks)
        bit_comments = "\n".join(f"  -- row {i:2d}: {ln}" for i, ln in enumerate(lines))

        lean_src = f"""import ZarankiewiczCore

/-!
# Formal Proof: Z({m}, {n}, 3, 3) ≥ {k}

- Previous best lower bound (Nov 2026 literature): `{prev_lb}` ({src})
- Certified lower bound: `{k}` (improvement: `+{k - prev_lb}`)
- Certified upper bound: `{ub}` (prev literature UB: `{prev_ub}`, remaining gap: `{ub - k}`)
- Witness SHA-256: `{sha}`
-/

namespace Zarankiewicz.Witnesses

/-- Row bitmasks for the `{m} × {n}` `K_{{3,3}}`-free witness with `{k}` ones:
{bit_comments}
-/
def masks_{m}_{n} : List Nat := [{mask_str}]

/-- Machine-checked kernel proof that `Z({m}, {n}, 3, 3) ≥ {k}`. -/
theorem {thm_name} : ZarankiewiczLowerBound {m} {n} {k} :=
  zarankiewicz_lower_bound_of_masks masks_{m}_{n} rfl rfl rfl

end Zarankiewicz.Witnesses
"""
        with open(os.path.join(WIT_LEAN_DIR, f"{mod_name}.lean"), "w", encoding="utf-8", newline="\n") as f:
            f.write(lean_src)

        imports.append(f"import Witnesses.{mod_name}")
        axiom_checks.append(f"#print axioms Zarankiewicz.Witnesses.{thm_name}")

    for v in ub_improved:
        m, n, ub = v["m"], v["n"], v["ub"]
        axiom_checks.append(f"#print axioms Zarankiewicz.UpperCerts.zarankiewicz_{m}_{n}_le_{ub}")

    # Core structural lower-bound & upper-bound theorems
    core_checks = [
        "#print axioms Zarankiewicz.zarankiewicz_lower_bound_of_masks",
        "#print axioms Zarankiewicz.zarankiewicz_monotone_col",
        "#print axioms Zarankiewicz.zarankiewicz_two_one_col",
        "#print axioms Zarankiewicz.zarankiewicz_symm",
        "#print axioms Zarankiewicz.kst_k22_rows",
        "#print axioms Zarankiewicz.kst_k23_rows",
        "#print axioms Zarankiewicz.kst_k23_cols",
        "#print axioms Zarankiewicz.kst_k33_rows",
        "#print axioms Zarankiewicz.z22UB_of_split_row",
        "#print axioms Zarankiewicz.z23UB_of_split_col",
        "#print axioms Zarankiewicz.z23UB_of_roman_col_filtered",
        "#print axioms Zarankiewicz.z33UB_of_roman_row_filtered",
        "#print axioms Zarankiewicz.z33UB_of_roman_row_split_filtered",
        "#print axioms Zarankiewicz.z23UB_12_12_60",
        "#print axioms Zarankiewicz.z23UB_13_12_64",
        "#print axioms Zarankiewicz.Z23Cert.z23UB_of_checkZ23",
    ]

    master_src = "\n".join(imports) + "\n\n" + f"""/-!
# Zarankiewicz Frontier — Complete Kernel-Verified Lower & Upper Bound Audit Module

Imports all {len(with_witness)} frontier lower-bound witness certificates and all {len(ub_improved)} new upper-bound
certificates, and prints the exact axioms used by every theorem directly from Lean 4.36.0's kernel.
-/

""" + "\n".join(axiom_checks) + "\n\n" + "\n".join(core_checks) + "\n"

    with open(os.path.join(LEAN_DIR, "ZarankiewiczFrontier.lean"), "w", encoding="utf-8", newline="\n") as f:
        f.write(master_src)

    with open(os.path.join(ROOT, "witnesses", "SHA256SUMS.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(sha_lines) + "\n")

    print(f"Generated {len(with_witness)} Lean 4 LB witness modules + audited {len(ub_improved)} UB certificates + {len(core_checks)} general theorems.")


if __name__ == "__main__":
    main()
