#!/usr/bin/env python3
"""Phase 6: Ejection-Chain BFS + Shared Elite Pool attack on all min_viol<=2 cells."""
import json
import os
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SEARCH = f"{ROOT}/zarankiewicz_search_v6"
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
    results = json.load(open(STATUS_FILE))
    # Prioritize ALL min_viol==1 cells first, then min_viol==2 cells + gap-1 closure!
    targets = [
        # All 6 min_viol==1 cells!
        (13, 23, 25.0),
        (14, 20, 25.0),
        (14, 23, 25.0),
        (15, 20, 25.0),
        (16, 19, 25.0),
        (16, 23, 25.0),
        # All 5 min_viol==2 cells (including gap-1 (16,17)!)
        (16, 17, 30.0),
        (14, 21, 20.0),
        (14, 22, 20.0),
        (15, 23, 20.0),
        (16, 18, 20.0),
        # Propagate any new records to (16,20), (16,21), (16,22), (15,21), (15,22)
        (16, 20, 20.0),
        (16, 21, 20.0),
        (16, 22, 20.0),
        (15, 21, 20.0),
        (15, 22, 20.0),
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
                print(f"[PHASE 6 BOOM!] Z({m},{n},3,3) >= {target} (orig={v['prev_lb']}, +{target - v['prev_lb']}, UB={ub}) in {dt:.2f}s | {vinfo}{tag}", flush=True)
                target += 1
            else:
                diag = " | ".join(ln.strip() for ln in res.stderr.splitlines() if ln.strip())
                print(f"[p6 stop] ({m},{n}) at {target - 1} (failed {target} in {dt:.1f}s) {diag}", flush=True)
                break

    tot_gain = sum(v["improvement"] for v in results.values() if v["improvement"] > 0)
    print(f"\n=== PHASE 6 COMPLETE: +{found_cnt} MORE edges cracked! Total LB gain = +{tot_gain} ===", flush=True)


if __name__ == "__main__":
    main()
