#!/usr/bin/env python3
"""
Phase 8: Exact k-Column Repacking Large Neighborhood Search (col_repack_lns).
Explores the exact viol==0 K_{3,3}-free manifold by deleting k in {2,3} columns
and solving the exact optimal column-repacking subproblem over all 2^m column bitmasks!
Every candidate is IMMEDIATELY verified by Pillar 1 (C++ 6-loop) AND Pillar 2 (Python dual).
"""
import json
import os
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LNS = f"{ROOT}/col_repack_lns"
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


def gather_same_m_seeds(m, n, results):
    seeds = []
    for dn in [0, 1, -1, 2, -2]:
        k = f"{m},{n+dn}"
        if k in results and results[k].get("witness") and os.path.exists(results[k]["witness"]):
            seeds.append(results[k]["witness"])
    orb = f"{ORB_DIR}/orb_{m}_{n}.txt"
    if os.path.exists(orb):
        seeds.append(orb)
    return seeds[:5]


def main():
    results = json.load(open(STATUS_FILE))
    # Prioritize stub-column & large-gap cells first, then ALL frontier cells!
    targets = [
        (14, 20, 20.0),
        (15, 20, 20.0),
        (15, 21, 20.0),
        (15, 22, 20.0),
        (15, 23, 20.0),
        (16, 19, 20.0),
        (16, 20, 20.0),
        (16, 21, 20.0),
        (16, 22, 20.0),
        (16, 23, 20.0),
        (14, 21, 20.0),
        (14, 22, 20.0),
        (14, 23, 20.0),
        (13, 20, 15.0),
        (13, 21, 15.0),
        (13, 23, 15.0),
        (15, 19, 15.0),
        (16, 18, 15.0),
        (14, 19, 15.0),
        (13, 19, 15.0),
        (12, 17, 15.0),
        (16, 17, 15.0),
    ]

    found_cnt = 0
    for m, n, tsec in targets:
        key = f"{m},{n}"
        v = results[key]
        cur_lb = v["new_lb"]
        ub = v["ub"]
        target = cur_lb + 1
        while target <= ub:
            seeds = gather_same_m_seeds(m, n, results)
            out_path = f"{WIT_DIR}/z_{m}_{n}_{target}.txt"
            cmd = [LNS, str(m), str(n), str(target), str(tsec), out_path] + seeds
            t0 = time.time()
            res = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            if res.returncode == 0 and os.path.exists(out_path):
                # Read actual ones (LNS might even jump by +2!)
                lines = [ln.strip() for ln in open(out_path) if ln.strip()]
                actual = sum(ln.count("1") for ln in lines)
                if actual > target:
                    final_path = f"{WIT_DIR}/z_{m}_{n}_{actual}.txt"
                    os.rename(out_path, final_path)
                    out_path = final_path
                vinfo = verify_both(out_path, m, n, actual)
                found_cnt += (actual - cur_lb)
                cur_lb = actual
                results[key]["new_lb"] = actual
                results[key]["improvement"] = actual - results[key]["prev_lb"]
                results[key]["closed"] = (actual == ub)
                results[key]["witness"] = out_path
                with open(STATUS_FILE, "w") as f:
                    json.dump(results, f, indent=2, sort_keys=True)
                tag = " *** CLOSED!! ***" if actual == ub else ""
                print(f"[PHASE 8 LNS BOOM!!] Z({m},{n},3,3) >= {actual} (orig={v['prev_lb']}, +{actual - v['prev_lb']}, UB={ub}) in {dt:.2f}s | {vinfo}{tag}", flush=True)
                target = actual + 1
            else:
                diag = " | ".join(ln.strip() for ln in res.stderr.splitlines() if ln.strip())
                print(f"[lns stop] ({m},{n}) at {target - 1} ({res.stdout.strip()}) {diag}", flush=True)
                break

    tot_gain = sum(v["improvement"] for v in results.values() if v["improvement"] > 0)
    print(f"\n=== PHASE 8 LNS COMPLETE: +{found_cnt} MORE edges cracked! Total LB gain = +{tot_gain} ===", flush=True)


if __name__ == "__main__":
    main()
