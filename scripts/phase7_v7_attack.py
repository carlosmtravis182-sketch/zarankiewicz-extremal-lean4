#!/usr/bin/env python3
"""
Phase 7 Deep Attack using zarankiewicz_search_v7:
  - 2 cores: Dedicated viol==1 exact 2-out/2-in repair + deep ejection-chain BFS (max_nodes=900)
  - 2 cores: L1-cached Dynamic Triple-Weighting Breakout Tabu + Ruin-and-Recreate
  - 4 cores: Clean detailed-balance Bitmask Parallel Tempering SA (exact Hamiltonian replica exchange)
  - Two-tier non-starving ring-buffer Elite Pool (V1 never overwritten by V2!)
Every candidate witness is IMMEDIATELY verified by BOTH Pillar 1 (C++ 6-loop) AND Pillar 2 (Python dual).
"""
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SEARCH = f"{ROOT}/zarankiewicz_search_v7"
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
    for k in [f"{m},{n}", f"{m},{n-1}", f"{m-1},{n}", f"{m},{n+1}", f"{m+1},{n}"]:
        if k in results and results[k].get("witness") and os.path.exists(results[k]["witness"]):
            seeds.append(results[k]["witness"])
    orb = f"{ORB_DIR}/orb_{m}_{n}.txt"
    if os.path.exists(orb):
        seeds.append(orb)
    return seeds[:6]


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "batch1"
    results = json.load(open(STATUS_FILE))

    if mode == "batch1":
        # Priority: 6 known min_viol==1 targets + gap-1 & gap-2 cells
        targets = [
            (13, 23, 35.0),
            (14, 20, 35.0),
            (14, 23, 35.0),
            (15, 20, 35.0),
            (16, 19, 35.0),
            (16, 23, 35.0),
            (13, 21, 30.0),
            (14, 19, 30.0),
            (13, 19, 30.0),
            (12, 17, 30.0),
            (16, 17, 30.0),
        ]
    else:
        # Remaining cells + cascade re-attack
        targets = [
            (14, 21, 30.0),
            (14, 22, 30.0),
            (15, 19, 25.0),
            (15, 21, 30.0),
            (15, 22, 30.0),
            (15, 23, 30.0),
            (16, 18, 25.0),
            (16, 20, 30.0),
            (16, 21, 30.0),
            (16, 22, 30.0),
            (13, 20, 25.0),
        ]

    found_cnt = 0
    for m, n, tsec in targets:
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
                found_cnt += 1
                results[key]["new_lb"] = target
                results[key]["improvement"] = target - results[key]["prev_lb"]
                results[key]["closed"] = (target == ub)
                results[key]["witness"] = out_path
                with open(STATUS_FILE, "w") as f:
                    json.dump(results, f, indent=2, sort_keys=True)
                tag = " *** CLOSED!! ***" if target == ub else ""
                print(f"[PHASE 7 BOOM!] Z({m},{n},3,3) >= {target} (orig={v['prev_lb']}, +{target - v['prev_lb']}, UB={ub}) in {dt:.2f}s | {vinfo}{tag}", flush=True)
                target += 1
            else:
                diag = " | ".join(ln.strip() for ln in res.stderr.splitlines() if ln.strip())
                print(f"[p7 stop] ({m},{n}) at {target - 1} (failed {target} in {dt:.1f}s) {diag}", flush=True)
                break

    tot_gain = sum(v["improvement"] for v in results.values() if v["improvement"] > 0)
    print(f"\n=== PHASE 7 ({mode}) COMPLETE: +{found_cnt} MORE edges cracked! Total LB gain = +{tot_gain} ===", flush=True)


if __name__ == "__main__":
    main()
