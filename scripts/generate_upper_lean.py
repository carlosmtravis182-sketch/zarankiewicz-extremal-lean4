#!/usr/bin/env python3
"""
Generate pure Lean 4.36.0 kernel-verified upper-bound certificates
(`lean/ZarankiewiczUpperCerts.lean`) proving all improved upper bounds on Z(m, n, 3, 3)
directly in Lean 4.36.0's trusted kernel using:
- Elementary KST / Roman / two-sided split-filtered Roman / deletion rules in `lean/ZarankiewiczUpper.lean`,
- Pure combinatorial `D(11, 4, 2) = 6` grid proofs (`Z(12,12,2,3) ≤ 60`, `Z(13,12,2,3) ≤ 64`) in `lean/ZarankiewiczZ23Exact.lean`,
- Sound kernel-checked symmetry-breaking + column-degree refutation certificates
  (`Z(9,12,2,3) ≤ 46`, `Z(12,10,2,3) ≤ 53`, `Z(13,10,2,3) ≤ 56`,
   `Z(15,11,2,3) ≤ 68`, `Z(13,13,2,3) ≤ 68`, `Z(14,13,2,3) ≤ 72`)
  in `lean/ZarankiewiczZ23Cert.lean` and `lean/Z23Certs/Cert_*.lean`.
"""
import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STATUS_FILE = f"{ROOT}/frontier_results.json"
OUT_LEAN = f"{ROOT}/lean/ZarankiewiczUpperCerts.lean"

MAXN = 25


def compute_derivation():
    # ============================================================
    # LEVEL 1: Z22
    # ============================================================
    Z22 = {(p, q): p * q for p in range(MAXN + 1) for q in range(MAXN + 1)}
    Z22_pr = {(p, q): ("base",) for p in range(MAXN + 1) for q in range(MAXN + 1)}

    for _ in range(30):
        ch = False
        for p in range(2, MAXN + 1):
            for q in range(p, MAXN + 1):
                while Z22[(p, q)] > 0:
                    U = Z22[(p, q)] - 1
                    pr = None
                    for qv in range(1, q + 2):
                        if q * (q - 1) + p * qv * (qv + 1) < 2 * qv * (U + 1):
                            pr = ("kst_rows", qv); break
                    if pr is None:
                        for qv in range(1, p + 2):
                            if p * (p - 1) + q * qv * (qv + 1) < 2 * qv * (U + 1):
                                pr = ("kst_cols", qv); break
                    if pr is None and p * Z22[(p - 1, q)] < (p - 1) * (U + 1):
                        pr = ("del_row", Z22[(p - 1, q)])
                    if pr is None and q * Z22[(p, q - 1)] < (q - 1) * (U + 1):
                        pr = ("del_col", Z22[(p, q - 1)])
                    if pr is None and all(d + (p - 1) + Z22[(p - 1, q - d)] <= U
                                          for d in range(q + 1) if U + 1 <= p * d):
                        pr = ("split_row", tuple(Z22[(p - 1, k)] for k in range(q + 1)))
                    if pr is None and all(e + (q - 1) + Z22[(p - e, q - 1)] <= U
                                          for e in range(p + 1) if U + 1 <= q * e):
                        pr = ("split_col", tuple(Z22[(k, q - 1)] for k in range(p + 1)))
                    if pr is not None:
                        Z22[(p, q)] = Z22[(q, p)] = U
                        Z22_pr[(p, q)] = pr
                        Z22_pr[(q, p)] = ("symm", p, q) if p != q else pr
                        ch = True
                    else:
                        break
        if not ch:
            break

    # ============================================================
    # LEVEL 2: Z23
    # ============================================================
    Z23 = {(a, b): a * b for a in range(MAXN + 1) for b in range(MAXN + 1)}
    Z23_pr = {(a, b): ("base",) for a in range(MAXN + 1) for b in range(MAXN + 1)}

    for _ in range(30):
        ch = False
        for a in range(2, MAXN + 1):
            for b in range(3, MAXN + 1):
                while Z23[(a, b)] > 0:
                    U = Z23[(a, b)] - 1
                    pr = None
                    for qv in range(2, b + 2):
                        if b * (b - 1) * (b - 2) + a * (2 * (qv + 1) * qv * (qv - 1)) < 3 * qv * (qv - 1) * (U + 1):
                            pr = ("kst_rows", qv); break
                    if pr is None:
                        for qv in range(1, a + 2):
                            if 2 * a * (a - 1) + b * qv * (qv + 1) < 2 * qv * (U + 1):
                                pr = ("kst_cols", qv); break
                    if pr is None and a * Z23[(a - 1, b)] < (a - 1) * (U + 1):
                        pr = ("del_row", Z23[(a - 1, b)])
                    if pr is None and b * Z23[(a, b - 1)] < (b - 1) * (U + 1):
                        pr = ("del_col", Z23[(a, b - 1)])
                    if pr is None and all(e + Z22[(e, b - 1)] + Z23[(a - e, b - 1)] <= U
                                          for e in range(a + 1) if U + 1 <= b * e):
                        pr = ("split_col",
                              tuple(Z22[(e, b - 1)] for e in range(a + 1)),
                              tuple(Z23[(k, b - 1)] for k in range(a + 1)))
                    if pr is None:
                        qv = (U + 1) // a
                        U_del = Z23[(a, b - 1)]
                        emin = max(0, (U + 1) - U_del)
                        for den in [1, 2, 3, 4, 5, 6]:
                            for num in range(0, min(2 * qv * den, 12 * den) + 1):
                                if emin <= a:
                                    beta_f = max(den * Z22[(e, b - 1)] - num * e for e in range(emin, a + 1))
                                    if beta_f >= 0 and num * (U + 1) + b * beta_f + den * (a * (qv * (qv + 1))) < den * (2 * qv * (U + 1)):
                                        pr = ("roman_col_filt", U_del, qv, den, num, beta_f,
                                              tuple(Z22[(e, b - 1)] for e in range(a + 1)))
                                        break
                            if pr is not None:
                                break
                    if pr is None:
                        if (a, b, U) == (9, 12, 46) and Z23[(8, 12)] == 42:
                            pr = ("cert_9_12",)
                        elif (a, b, U) == (12, 12, 60) and Z23[(11, 12)] == 56 and Z22[(6, 11)] == 24 and Z22[(7, 11)] == 27:
                            pr = ("exact_12_12",)
                        elif (a, b, U) == (13, 12, 64) and Z23[(12, 12)] == 60 and Z22[(6, 11)] == 24 and Z22[(7, 11)] == 27:
                            pr = ("exact_13_12",)
                        elif (a, b, U) == (12, 10, 53) and Z23[(11, 10)] == 50:
                            pr = ("cert_12_10",)
                        elif (a, b, U) == (13, 10, 56) and Z23[(12, 10)] == 53:
                            pr = ("cert_13_10",)
                        elif (a, b, U) == (15, 11, 68) and Z23[(14, 11)] == 65:
                            pr = ("cert_15_11",)
                        elif (a, b, U) == (13, 13, 68) and Z23[(12, 13)] == 64 and Z23[(13, 12)] == 64:
                            pr = ("cert_13_13",)
                        elif (a, b, U) == (14, 13, 72) and Z23[(13, 13)] == 68 and Z23[(14, 12)] == 68:
                            pr = ("cert_14_13",)
                    if pr is not None:
                        Z23[(a, b)] = U
                        Z23_pr[(a, b)] = pr
                        ch = True
                    else:
                        break
        if not ch:
            break

    # ============================================================
    # LEVEL 3: Z33
    # ============================================================
    Z33 = {(m, n): m * n for m in range(MAXN + 1) for n in range(MAXN + 1)}
    Z33_pr = {(m, n): ("base",) for m in range(MAXN + 1) for n in range(MAXN + 1)}

    for _ in range(30):
        ch = False
        for m in range(3, 18):
            for n in range(m, 24):
                while Z33[(m, n)] > 0:
                    U = Z33[(m, n)] - 1
                    pr = None
                    for qv in range(2, n + 2):
                        if 2 * n * (n - 1) * (n - 2) + m * (2 * (qv + 1) * qv * (qv - 1)) < 3 * qv * (qv - 1) * (U + 1):
                            pr = ("kst_rows", qv); break
                    if pr is None:
                        for qv in range(2, m + 2):
                            if 2 * m * (m - 1) * (m - 2) + n * (2 * (qv + 1) * qv * (qv - 1)) < 3 * qv * (qv - 1) * (U + 1):
                                pr = ("kst_cols", qv); break
                    if pr is None and m * Z33[(m - 1, n)] < (m - 1) * (U + 1):
                        pr = ("del_row", Z33[(m - 1, n)])
                    if pr is None and n * Z33[(m, n - 1)] < (n - 1) * (U + 1):
                        pr = ("del_col", Z33[(m, n - 1)])
                    if pr is None:
                        qv = (U + 1) // n
                        U_del = Z33[(m - 1, n)]
                        dmin = max(0, (U + 1) - U_del)
                        for den in [1, 2, 3, 4, 5, 6]:
                            for num in range(0, min(2 * qv * den, 12 * den) + 1):
                                if dmin <= n:
                                    beta_f = max(den * Z23[(m - 1, d)] - num * d for d in range(dmin, n + 1))
                                    if beta_f >= 0 and num * (U + 1) + m * beta_f + den * (n * (qv * (qv + 1))) < den * (2 * qv * (U + 1)):
                                        pr = ("roman_row_filt", U_del, qv, den, num, beta_f,
                                              tuple(Z23[(m - 1, d)] for d in range(n + 1)))
                                        break
                            if pr is not None:
                                break
                    if pr is None:
                        qv = (U + 1) // m
                        U_del = Z33[(m, n - 1)]
                        emin = max(0, (U + 1) - U_del)
                        for den in [1, 2, 3, 4, 5, 6]:
                            for num in range(0, min(2 * qv * den, 12 * den) + 1):
                                if emin <= m:
                                    beta_f = max(den * Z23[(n - 1, e)] - num * e for e in range(emin, m + 1))
                                    if beta_f >= 0 and num * (U + 1) + n * beta_f + den * (m * (qv * (qv + 1))) < den * (2 * qv * (U + 1)):
                                        pr = ("roman_col_filt", U_del, qv, den, num, beta_f,
                                              tuple(Z23[(n - 1, e)] for e in range(m + 1)))
                                        break
                            if pr is not None:
                                break
                    if pr is None:
                        qv = (U + 1) // n
                        U_del = Z33[(m - 1, n)]
                        feas = [d for d in range(n + 1)
                                if U + 1 <= U_del + d and U + 1 <= d + Z23[(m - 1, d)] + Z33[(m - 1, n - d)]]
                        if feas:
                            for den in [1, 2, 3, 4, 5, 6, 7, 8]:
                                for num in range(0, min(2 * qv * den, 12 * den) + 1):
                                    beta_f = max(den * Z23[(m - 1, d)] - num * d for d in feas)
                                    if beta_f >= 0 and num * (U + 1) + m * beta_f + den * (n * (qv * (qv + 1))) < den * (2 * qv * (U + 1)):
                                        pr = ("roman_row_split_filt", U_del, qv, den, num, beta_f,
                                              tuple(Z23[(m - 1, d)] for d in range(n + 1)),
                                              tuple(Z33[(m - 1, k)] for k in range(n + 1)))
                                        break
                                if pr is not None:
                                    break
                    if pr is None:
                        qv = (U + 1) // m
                        U_del = Z33[(m, n - 1)]
                        feas = [e for e in range(m + 1)
                                if U + 1 <= U_del + e and U + 1 <= e + Z23[(n - 1, e)] + Z33[(m - e, n - 1)]]
                        if feas:
                            for den in [1, 2, 3, 4, 5, 6, 7, 8]:
                                for num in range(0, min(2 * qv * den, 12 * den) + 1):
                                    beta_f = max(den * Z23[(n - 1, e)] - num * e for e in feas)
                                    if beta_f >= 0 and num * (U + 1) + n * beta_f + den * (m * (qv * (qv + 1))) < den * (2 * qv * (U + 1)):
                                        pr = ("roman_col_split_filt", U_del, qv, den, num, beta_f,
                                              tuple(Z23[(n - 1, e)] for e in range(m + 1)),
                                              tuple(Z33[(k, n - 1)] for k in range(m + 1)))
                                        break
                                if pr is not None:
                                    break
                    if pr is not None:
                        Z33[(m, n)] = Z33[(n, m)] = U
                        Z33_pr[(m, n)] = pr
                        Z33_pr[(n, m)] = ("symm", m, n) if m != n else pr
                        ch = True
                    else:
                        break
        if not ch:
            break

    return Z22, Z22_pr, Z23, Z23_pr, Z33, Z33_pr


def main():
    Z22, Z22_pr, Z23, Z23_pr, Z33, Z33_pr = compute_derivation()
    results = json.load(open(STATUS_FILE))

    # Collect target frontier cells where our pure UB beats the Nov-2026 UB!
    targets = []
    for key, v in sorted(results.items(), key=lambda kv: (kv[1]["m"], kv[1]["n"])):
        m, n = v["m"], v["n"]
        prev_ub = v.get("prev_ub", v["ub"])
        our_ub = Z33[(m, n)]
        v["prev_ub"] = prev_ub
        if our_ub < prev_ub:
            v["ub"] = our_ub
            v["ub_improvement"] = prev_ub - our_ub
            v["closed"] = (v["new_lb"] == our_ub)
            targets.append((m, n, our_ub, prev_ub))
        else:
            v["ub_improvement"] = 0

    # Topological dependency collector across (level, a, b)
    visited = set()
    order = []

    def visit(level, a, b):
        node = (level, a, b)
        if node in visited:
            return
        visited.add(node)
        if level == 22:
            pr = Z22_pr[(a, b)]
            kind = pr[0]
            if kind == "symm":
                visit(22, pr[1], pr[2])
            elif kind == "del_row":
                visit(22, a - 1, b)
            elif kind == "del_col":
                visit(22, a, b - 1)
            elif kind == "split_row":
                for k in range(b + 1):
                    visit(22, a - 1, k)
            elif kind == "split_col":
                for k in range(a + 1):
                    visit(22, k, b - 1)
        elif level == 23:
            pr = Z23_pr[(a, b)]
            kind = pr[0]
            if kind == "del_row":
                visit(23, a - 1, b)
            elif kind == "del_col":
                visit(23, a, b - 1)
            elif kind == "split_col":
                for e in range(a + 1):
                    visit(22, e, b - 1)
                    visit(23, e, b - 1)
            elif kind == "roman_col_filt":
                visit(23, a, b - 1)
                for e in range(a + 1):
                    visit(22, e, b - 1)
            elif kind == "cert_9_12":
                visit(23, 8, 12)
            elif kind == "exact_12_12":
                visit(23, 11, 12)
                visit(22, 6, 11)
                visit(22, 7, 11)
            elif kind == "exact_13_12":
                visit(23, 12, 12)
                visit(22, 6, 11)
                visit(22, 7, 11)
            elif kind == "cert_12_10":
                visit(23, 11, 10)
            elif kind == "cert_13_10":
                visit(23, 12, 10)
            elif kind == "cert_15_11":
                visit(23, 14, 11)
            elif kind == "cert_13_13":
                visit(23, 12, 13)
                visit(23, 13, 12)
            elif kind == "cert_14_13":
                visit(23, 13, 13)
                visit(23, 14, 12)
        elif level == 33:
            pr = Z33_pr[(a, b)]
            kind = pr[0]
            if kind == "symm":
                visit(33, pr[1], pr[2])
            elif kind == "del_row":
                visit(33, a - 1, b)
            elif kind == "del_col":
                visit(33, a, b - 1)
            elif kind == "roman_row_filt":
                visit(33, a - 1, b)
                for d in range(b + 1):
                    visit(23, a - 1, d)
            elif kind == "roman_col_filt":
                visit(33, a, b - 1)
                for e in range(a + 1):
                    visit(23, b - 1, e)
            elif kind == "roman_row_split_filt":
                visit(33, a - 1, b)
                for d in range(b + 1):
                    visit(23, a - 1, d)
                    visit(33, a - 1, d)
            elif kind == "roman_col_split_filt":
                visit(33, a, b - 1)
                for e in range(a + 1):
                    visit(23, b - 1, e)
                    visit(33, e, b - 1)
        order.append(node)

    for m, n, _, _ in targets:
        visit(33, m, n)

    print(f"Minimal DAG size: {len(order)} lemmas "
          f"(Z22={sum(1 for x in order if x[0]==22)}, "
          f"Z23={sum(1 for x in order if x[0]==23)}, "
          f"Z33={sum(1 for x in order if x[0]==33)})")

    lines = [
        "import ZarankiewiczUpper",
        "import ZarankiewiczZ23Exact",
        "import Z23Certs.Cert_9_12",
        "import Z23Certs.Cert_12_10",
        "import Z23Certs.Cert_13_10",
        "import Z23Certs.Cert_15_11",
        "import Z23Certs.Cert_13_13",
        "import Z23Certs.Cert_14_13",
        "",
        "/-!",
        "# Kernel-Verified Upper Bounds for Zarankiewicz Numbers `Z(m, n, 3, 3)`",
        "",
        f"Auto-generated minimal derivation DAG ({len(order)} lemmas) certifying",
        f"{len(targets)} improved upper bounds (-{sum(p - u for _, _, u, p in targets)} edges total)",
        "directly in Lean 4.36.0's trusted kernel (zero Mathlib, zero `sorry`, zero `native_decide`).",
        "-/",
        "",
        "namespace Zarankiewicz.UpperCerts",
        "",
        "open Zarankiewicz.Z23Certs",
        "",
    ]

    def match_proof(vals, name_fn):
        arms = "\n".join(f"      | {i}, _ => {name_fn(i)}" for i in range(len(vals)))
        return f"fun k hk => match k, hk with\n{arms}\n      | _ + {len(vals)}, hk => absurd hk (by omega)"

    def list_fn(vals):
        s = ", ".join(str(x) for x in vals)
        return f"(fun k => ([{s}] : List Nat).getD k 0)"

    for level, a, b in order:
        if level == 22:
            U = Z22[(a, b)]
            pr = Z22_pr[(a, b)]
            kind = pr[0]
            nm = f"ub22_{a}_{b}"
            if kind == "base":
                body = "z22UB_base"
            elif kind == "symm":
                body = f"z22UB_symm ub22_{pr[1]}_{pr[2]}"
            elif kind == "kst_rows":
                body = f"z22UB_of_kst_rows (q := {pr[1]}) (by decide)"
            elif kind == "kst_cols":
                body = f"z22UB_symm (z22UB_of_kst_rows (q := {pr[1]}) (by decide))"
            elif kind == "del_row":
                body = f"z22UB_of_del_row (by decide) ub22_{a-1}_{b} (by decide)"
            elif kind == "del_col":
                body = f"z22UB_symm (z22UB_of_del_row (by decide) (z22UB_symm ub22_{a}_{b-1}) (by decide))"
            elif kind == "split_row":
                vals = pr[1]
                fn_s = list_fn(vals)
                mp = match_proof(vals, lambda k: f"ub22_{a-1}_{k}")
                body = (f"z22UB_of_split_row (by decide) {fn_s}\n"
                        f"    ({mp})\n"
                        f"    (forall_le_of_checkAllBelow (P := fun d => {U + 1} ≤ {a} * d → d + ({a} - 1) + {fn_s} ({b} - d) ≤ {U}) rfl)")
            elif kind == "split_col":
                vals = pr[1]
                fn_s = list_fn(vals)
                mp = match_proof(vals, lambda k: f"z22UB_symm ub22_{k}_{b-1}")
                body = (f"z22UB_symm (z22UB_of_split_row (by decide) {fn_s}\n"
                        f"    ({mp})\n"
                        f"    (forall_le_of_checkAllBelow (P := fun e => {U + 1} ≤ {b} * e → e + ({b} - 1) + {fn_s} ({a} - e) ≤ {U}) rfl))")
            else:
                raise RuntimeError(f"Unknown Z22 kind {kind}")
            lines.append(f"theorem {nm} : Z22UB {a} {b} {U} :=\n  {body}\n")

        elif level == 23:
            U = Z23[(a, b)]
            pr = Z23_pr[(a, b)]
            kind = pr[0]
            nm = f"ub23_{a}_{b}"
            if kind == "base":
                body = "z23UB_base"
            elif kind == "kst_rows":
                body = f"z23UB_of_kst_rows (q := {pr[1]}) (by decide)"
            elif kind == "kst_cols":
                body = f"z23UB_of_kst_cols (q := {pr[1]}) (by decide)"
            elif kind == "del_row":
                body = f"z23UB_of_del_row (by decide) ub23_{a-1}_{b} (by decide)"
            elif kind == "del_col":
                body = f"z23UB_of_del_col (by decide) ub23_{a}_{b-1} (by decide)"
            elif kind == "split_col":
                vals22, vals23 = pr[1], pr[2]
                f22_s, f23_s = list_fn(vals22), list_fn(vals23)
                mp22 = match_proof(vals22, lambda e: f"ub22_{e}_{b-1}")
                mp23 = match_proof(vals23, lambda k: f"ub23_{k}_{b-1}")
                body = (f"z23UB_of_split_col (by decide) {f22_s} {f23_s}\n"
                        f"    ({mp22})\n"
                        f"    ({mp23})\n"
                        f"    (forall_le_of_checkAllBelow (P := fun e => {U + 1} ≤ {b} * e → e + {f22_s} e + {f23_s} ({a} - e) ≤ {U}) rfl)")
            elif kind == "roman_col_filt":
                _, U_del, qv, den, num, beta, vals22 = pr
                f22_s = list_fn(vals22)
                mp22 = match_proof(vals22, lambda e: f"ub22_{e}_{b-1}")
                body = (f"z23UB_of_roman_col_filtered (U_del := {U_del}) (q := {qv}) (den := {den}) (num := {num}) (beta := {beta})\n"
                        f"    ub23_{a}_{b-1} {f22_s}\n"
                        f"    ({mp22})\n"
                        f"    (forall_le_of_checkAllBelow (P := fun e => {U + 1} ≤ {U_del} + e → {den} * {f22_s} e ≤ {num} * e + {beta}) rfl)\n"
                        f"    (by decide) (by decide)")
            elif kind == "cert_9_12":
                body = "z23_9_12_le_46 ub23_8_12"
            elif kind == "exact_12_12":
                body = "z23UB_12_12_60 ub23_11_12 ub22_6_11 ub22_7_11"
            elif kind == "exact_13_12":
                body = "z23UB_13_12_64 ub23_12_12 ub22_6_11 ub22_7_11"
            elif kind == "cert_12_10":
                body = "z23_12_10_le_53 ub23_11_10"
            elif kind == "cert_13_10":
                body = "z23_13_10_le_56 ub23_12_10"
            elif kind == "cert_15_11":
                body = "z23_15_11_le_68 ub23_14_11"
            elif kind == "cert_13_13":
                body = "z23_13_13_le_68 ub23_12_13 ub23_13_12"
            elif kind == "cert_14_13":
                body = "z23_14_13_le_72 ub23_13_13 ub23_14_12"
            else:
                raise RuntimeError(f"Unknown Z23 kind {kind}")
            lines.append(f"theorem {nm} : Z23UB {a} {b} {U} :=\n  {body}\n")

        elif level == 33:
            U = Z33[(a, b)]
            pr = Z33_pr[(a, b)]
            kind = pr[0]
            nm = f"ub33_{a}_{b}"
            if kind == "base":
                body = "z33UB_base"
            elif kind == "symm":
                body = f"z33UB_symm ub33_{pr[1]}_{pr[2]}"
            elif kind == "kst_rows":
                body = f"z33UB_of_kst_rows (q := {pr[1]}) (by decide)"
            elif kind == "kst_cols":
                body = f"z33UB_symm (z33UB_of_kst_rows (q := {pr[1]}) (by decide))"
            elif kind == "del_row":
                body = f"z33UB_of_del_row (by decide) ub33_{a-1}_{b} (by decide)"
            elif kind == "del_col":
                body = f"z33UB_symm (z33UB_of_del_row (by decide) (z33UB_symm ub33_{a}_{b-1}) (by decide))"
            elif kind == "roman_row_filt":
                _, U_del, qv, den, num, beta, vals23 = pr
                f23_s = list_fn(vals23)
                mp23 = match_proof(vals23, lambda d: f"ub23_{a-1}_{d}")
                body = (f"z33UB_of_roman_row_filtered (U_del := {U_del}) (q := {qv}) (den := {den}) (num := {num}) (beta := {beta})\n"
                        f"    ub33_{a-1}_{b} {f23_s}\n"
                        f"    ({mp23})\n"
                        f"    (forall_le_of_checkAllBelow (P := fun d => {U + 1} ≤ {U_del} + d → {den} * {f23_s} d ≤ {num} * d + {beta}) rfl)\n"
                        f"    (by decide) (by decide)")
            elif kind == "roman_col_filt":
                _, U_del, qv, den, num, beta, vals23 = pr
                f23_s = list_fn(vals23)
                mp23 = match_proof(vals23, lambda e: f"ub23_{b-1}_{e}")
                body = (f"z33UB_symm (z33UB_of_roman_row_filtered (U_del := {U_del}) (q := {qv}) (den := {den}) (num := {num}) (beta := {beta})\n"
                        f"    (z33UB_symm ub33_{a}_{b-1}) {f23_s}\n"
                        f"    ({mp23})\n"
                        f"    (forall_le_of_checkAllBelow (P := fun e => {U + 1} ≤ {U_del} + e → {den} * {f23_s} e ≤ {num} * e + {beta}) rfl)\n"
                        f"    (by decide) (by decide))")
            elif kind == "roman_row_split_filt":
                _, U_del, qv, den, num, beta, vals23, vals33 = pr
                f23_s = list_fn(vals23)
                f33_s = list_fn(vals33)
                mp23 = match_proof(vals23, lambda d: f"ub23_{a-1}_{d}")
                mp33 = match_proof(vals33, lambda k: f"ub33_{a-1}_{k}")
                body = (f"z33UB_of_roman_row_split_filtered (U_del := {U_del}) (q := {qv}) (den := {den}) (num := {num}) (beta := {beta})\n"
                        f"    ub33_{a-1}_{b} {f23_s}\n"
                        f"    ({mp23})\n"
                        f"    {f33_s}\n"
                        f"    ({mp33})\n"
                        f"    (forall_le_of_checkAllBelow (P := fun d => {U + 1} ≤ {U_del} + d → {U + 1} ≤ d + {f23_s} d + {f33_s} ({b} - d) → {den} * {f23_s} d ≤ {num} * d + {beta}) rfl)\n"
                        f"    (by decide) (by decide)")
            elif kind == "roman_col_split_filt":
                _, U_del, qv, den, num, beta, vals23, vals33 = pr
                f23_s = list_fn(vals23)
                f33_s = list_fn(vals33)
                mp23 = match_proof(vals23, lambda e: f"ub23_{b-1}_{e}")
                mp33 = match_proof(vals33, lambda k: f"z33UB_symm ub33_{k}_{b-1}")
                body = (f"z33UB_symm (z33UB_of_roman_row_split_filtered (U_del := {U_del}) (q := {qv}) (den := {den}) (num := {num}) (beta := {beta})\n"
                        f"    (z33UB_symm ub33_{a}_{b-1}) {f23_s}\n"
                        f"    ({mp23})\n"
                        f"    {f33_s}\n"
                        f"    ({mp33})\n"
                        f"    (forall_le_of_checkAllBelow (P := fun e => {U + 1} ≤ {U_del} + e → {U + 1} ≤ e + {f23_s} e + {f33_s} ({a} - e) → {den} * {f23_s} e ≤ {num} * e + {beta}) rfl)\n"
                        f"    (by decide) (by decide))")
            else:
                raise RuntimeError(f"Unknown Z33 kind {kind}")
            lines.append(f"theorem {nm} : ZarankiewiczUpperBound {a} {b} {U} :=\n  {body}\n")

    lines.append(f"/-! ## Public Named Theorems for All {len(targets)} New Improved Upper Bounds -/\n")
    for m, n, our_ub, prev_ub in targets:
        lines.append(f"/-- Machine-checked pure Lean 4 proof that `Z({m}, {n}, 3, 3) ≤ {our_ub}` (tightens literature UB `{prev_ub}` by `-{prev_ub - our_ub}`). -/")
        lines.append(f"theorem zarankiewicz_{m}_{n}_le_{our_ub} : ZarankiewiczUpperBound {m} {n} {our_ub} := ub33_{m}_{n}\n")

    lines.append("end Zarankiewicz.UpperCerts\n")

    with open(OUT_LEAN, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))

    with open(STATUS_FILE, "w", encoding="utf-8", newline="\n") as f:
        json.dump(results, f, indent=2, sort_keys=True)

    print(f"Wrote {OUT_LEAN} with {len(targets)} public upper-bound theorems (-{sum(p-u for _,_,u,p in targets)} edges) and updated {STATUS_FILE}.")


if __name__ == "__main__":
    main()
