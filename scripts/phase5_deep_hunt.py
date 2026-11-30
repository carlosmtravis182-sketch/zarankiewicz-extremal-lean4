#!/usr/bin/env python3
"""
Phase 5 Deep Hunt: Multi-seed (own + Z_k orbit + neighbors) attack using v5
(Breakout Dynamic Weighting + L1-cached Tabu + Ruin-and-Recreate + Bitmask PT-SA + Depth-2 Polish).
Every single candidate is IMMEDIATELY verified by BOTH C++ 6-loop brute force AND Python dual checker.
"""
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SEARCH = f"{ROOT}/zarankiewicz_search_v5"
VERIFY_CPP = f"{ROOT}/verify_bruteforce"
VERIFY_PY = f"{ROOT}/scripts/verify_witness.py"
WIT_DIR = f"{ROOT}/witnesses"
ORB_DIR = f"{ROOT}/orbit_seeds"
STATUS_FILE = f"{ROOT}/frontier_results.json"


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


def gather_seeds(m, n, results):
    seeds = []
    # 1. Own current witness
    key = f"{m},{n}"
    if key in results and results[key].get("witness") and os.path.exists(results[key]["witness"]):
        seeds.append(results[key]["witness"])
    # 2. Z_k orbit seed for (m, n)
    orb = f"{ORB_DIR}/orb_{m}_{n}.txt"
    if os.path.exists(orb):
        seeds.append(orb)
    # 3. Neighbor witnesses (m, n-1), (m-1, n), (m, n+1), (m+1, n)
    for dm, dn in [(0, -1), (-1, 0), (0, 1), (1, 0)]:
        nk = f"{m+dm},{n+dn}"
        if nk in results and results[nk].get("witness") and os.path.exists(results[nk]["witness"]):
            seeds.append(results[nk]["witness"])
    return seeds[:5]


def main():
    results = json.load(open(STATUS_FILE))

    # First, check if orb_16_17.txt (132 ones!) passes verification and save it as a verified local witness for (16,17)
    orb1617 = f"{ORB_DIR}/orb_16_17.txt"
    if os.path.exists(orb1617) and not results["16,17"].get("witness"):
        w1617 = f"{WIT_DIR}/z_16_17_132.txt"
        with open(orb1617) as src, open(w1617, "w") as dst:
            dst.write(src.read())
        vinfo = verify_both(w1617, 16, 17, 132)
        results["16,17"]["witness"] = w1617
        with open(STATUS_FILE, "w") as f:
            json.dump(results, f, indent=2, sort_keys=True)
        print(f"[SAVED Z4 WITNESS] Z(16,17,3,3) >= 132 | {vinfo}", flush=True)

    # Order cells: prioritize small-gap closure targets AND high-slack cells!
    # Format: (m, n, timeout_sec)
    schedule = [
        # Gap-1 & Gap-2 closure targets first!
        (16, 17, 25.0),
        (13, 19, 25.0),
        (13, 21, 25.0),
        # High-potential sparse-row/sparse-col & larger-gap frontier cells
        (13, 20, 15.0),
        (13, 23, 15.0),
        (14, 19, 15.0),
        (14, 20, 15.0),
        (14, 21, 15.0),
        (14, 22, 15.0),
        (14, 23, 15.0),
        (15, 19, 15.0),
        (15, 20, 15.0),
        (15, 21, 15.0),
        (15, 22, 15.0),
        (15, 23, 15.0),
        (16, 18, 15.0),
        (16, 19, 15.0),
        (16, 20, 15.0),
        (16, 21, 15.0),
        (16, 22, 15.0),
        (16, 23, 15.0),
    ]

    total_new = 0
    for m, n, tsec in schedule:
        key = f"{m},{n}"
        v = results[key]
        cur_lb = v["new_lb"]
        ub = v["ub"]
        target = cur_lb + 1

        while target <= ub:
            seeds = gather_seeds(m, n, results)
            out_path = f"{WIT_DIR}/z_{m}_{n}_{target}.txt"
            cmd = [SEARCH, str(m), str(n), str(target), str(tsec), out_path] + seeds
            t0 = time.time()
            res = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            if res.returncode == 0 and os.path.exists(out_path):
                vinfo = verify_both(out_path, m, n, target)
                total_new += 1
                results[key]["new_lb"] = target
                results[key]["improvement"] = target - results[key]["prev_lb"]
                results[key]["closed"] = (target == ub)
                results[key]["witness"] = out_path
                with open(STATUS_FILE, "w") as f:
                    json.dump(results, f, indent=2, sort_keys=True)
                tag = " *** CLOSED!! ***" if target == ub else ""
                print(f"[PHASE 5 NEW!] Z({m},{n},3,3) >= {target} (orig={v['prev_lb']}, +{target - v['prev_lb']}, UB={ub}) in {dt:.2f}s | {vinfo}{tag}", flush=True)
                target += 1
            else:
                diag = " | ".join(ln.strip() for ln in res.stderr.splitlines() if ln.strip())
                print(f"[stop] ({m},{n}) at {target - 1} (failed {target} in {dt:.1f}s) {diag}", flush=True)
                break

    tot_gain = sum(v["improvement"] for v in results.values() if v["improvement"] > 0)
    print(f"\n=== PHASE 5 COMPLETE: +{total_new} additional edges found! Cumulative gain vs Nov-2026 baseline = +{tot_gain} ===", flush=True)


if __name__ == "__main__":
    main()
