#!/usr/bin/env python3
"""Systematic frontier sweep for open Zarankiewicz numbers Z(m, n, 3, 3)."""
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SEARCH = f"{ROOT}/zarankiewicz_search_v3"
VERIFY_CPP = f"{ROOT}/verify_bruteforce"
VERIFY_PY = f"{ROOT}/scripts/verify_witness.py"
WIT_DIR = f"{ROOT}/witnesses"
STATUS_FILE = f"{ROOT}/frontier_results.json"

# Merged state-of-the-art table as of Nov 2026:
# Sources: BNL (arXiv:2605.01120v3), Afrasyab (arXiv:2608.08154),
#          Hou (arXiv:2608.08549), Saurabh (arXiv:2608.26603), dfield (finite-zarankiewicz-closures)
# Format: (m, n): (best_known_LB, best_known_UB, lb_source)
OPEN_CELLS = [
    (12, 17, 102, 104, "BNL2026"),
    (13, 19, 118, 122, "Saurabh2026"),
    (13, 20, 120, 128, "ext(13,19)"),
    (13, 21, 127, 134, "BNL2026"),
    (13, 23, 139, 143, "dfield2026"),
    (14, 19, 126, 130, "Saurabh2026"),
    (14, 20, 128, 137, "dfield2026"),
    (14, 21, 131, 143, "BNL2026"),
    (14, 22, 139, 147, "dfield2026"),
    (14, 23, 141, 153, "dfield2026"),
    (15, 19, 134, 139, "dfield2026"),
    (15, 20, 138, 146, "BNL2026"),
    (15, 21, 140, 153, "dfield2026"),
    (15, 22, 143, 157, "BNL2026"),
    (15, 23, 149, 163, "BNL2026"),
    (16, 17, 132, 133, "Afrasyab2026"),
    (16, 18, 136, 140, "Saurabh2026"),
    (16, 19, 138, 147, "ext(16,18)"),
    (16, 20, 146, 155, "BNL2026"),
    (16, 21, 148, 162, "dfield2026"),
    (16, 22, 150, 167, "dfield2026"),
    (16, 23, 158, 173, "BNL2026"),
]


def verify_both(path, m, n, ones):
    r1 = subprocess.run([VERIFY_CPP, path, str(m), str(n), str(ones)],
                        capture_output=True, text=True)
    if r1.returncode != 0:
        raise RuntimeError(f"C++ verifier FAILED on {path}: {r1.stderr}")
    r2 = subprocess.run(["python3", VERIFY_PY, path, str(m), str(n), str(ones)],
                        capture_output=True, text=True)
    if r2.returncode != 0:
        raise RuntimeError(f"Python verifier FAILED on {path}: {r2.stderr}")
    return r2.stdout.strip()


def best_existing_witness(m, n):
    best_k = -1
    best_path = ""
    if not os.path.isdir(WIT_DIR):
        return -1, ""
    prefix = f"z_{m}_{n}_"
    for fn in os.listdir(WIT_DIR):
        if fn.startswith(prefix) and fn.endswith(".txt"):
            try:
                k = int(fn[len(prefix):-4])
                if k > best_k:
                    best_k = k
                    best_path = os.path.join(WIT_DIR, fn)
            except ValueError:
                pass
    return best_k, best_path


def find_seed(m, n):
    # Prefer own best witness, else best neighbor (m, n-1), (m-1, n), (m, n+1), (m+1, n)
    k, p = best_existing_witness(m, n)
    if p:
        return p
    candidates = []
    for dm, dn in [(0, -1), (-1, 0), (0, 1), (1, 0)]:
        kn, pn = best_existing_witness(m + dm, n + dn)
        if pn:
            candidates.append((kn, pn))
    if candidates:
        candidates.sort(reverse=True)
        return candidates[0][1]
    return ""


def main():
    timeout_sec = float(sys.argv[1]) if len(sys.argv) >= 2 else 10.0
    results = {}
    if os.path.exists(STATUS_FILE):
        results = json.load(open(STATUS_FILE))

    print(f"=== Starting Frontier Sweep (timeout={timeout_sec}s per target) ===", flush=True)
    for m, n, prev_lb, ub, src in OPEN_CELLS:
        key = f"{m},{n}"
        cur_best, cur_path = best_existing_witness(m, n)
        best_lb = max(prev_lb, cur_best)

        # Jump ahead slightly if gap is huge? No, climb +1 or +2 if fast!
        target = best_lb + 1
        while target <= ub:
            out_path = f"{WIT_DIR}/z_{m}_{n}_{target}.txt"
            seed = find_seed(m, n)
            cmd = [SEARCH, str(m), str(n), str(target), str(timeout_sec), out_path]
            if seed:
                cmd.append(seed)
            t0 = time.time()
            res = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            if res.returncode == 0 and os.path.exists(out_path):
                vinfo = verify_both(out_path, m, n, target)
                print(f"[NEW RECORD] Z({m},{n},3,3) >= {target} (prev={prev_lb}, UB={ub}, +{target - prev_lb}) in {dt:.2f}s | {vinfo}", flush=True)
                best_lb = target
                results[key] = {
                    "m": m, "n": n, "prev_lb": prev_lb, "prev_source": src,
                    "new_lb": best_lb, "ub": ub, "improvement": best_lb - prev_lb,
                    "closed": (best_lb == ub), "witness": out_path
                }
                with open(STATUS_FILE, "w") as f:
                    json.dump(results, f, indent=2, sort_keys=True)
                target += 1
            else:
                print(f"[stop] ({m},{n}) stopped at {best_lb} (failed target={target} in {dt:.1f}s; prev={prev_lb}, UB={ub})", flush=True)
                if key not in results:
                    results[key] = {
                        "m": m, "n": n, "prev_lb": prev_lb, "prev_source": src,
                        "new_lb": best_lb, "ub": ub, "improvement": best_lb - prev_lb,
                        "closed": (best_lb == ub), "witness": cur_path
                    }
                    with open(STATUS_FILE, "w") as f:
                        json.dump(results, f, indent=2, sort_keys=True)
                break

    print("\n=== SWEEP SUMMARY ===", flush=True)
    improved = [v for v in results.values() if v["improvement"] > 0]
    closed = [v for v in results.values() if v["closed"]]
    print(f"Improved cells: {len(improved)} / {len(OPEN_CELLS)} | Closed exact values: {len(closed)}", flush=True)
    for v in sorted(improved, key=lambda x: (x["m"], x["n"])):
        tag = " *** EXACT CLOSED ***" if v["closed"] else ""
        print(f"  Z({v['m']},{v['n']},3,3) >= {v['new_lb']} (was {v['prev_lb']} [{v['prev_source']}], +{v['improvement']}, UB={v['ub']}){tag}")


if __name__ == "__main__":
    main()
