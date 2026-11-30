#!/usr/bin/env python3
"""Phase 4: Direct high-density core seeding from our newly discovered dense cores."""
import json
import os
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SEARCH = f"{ROOT}/zarankiewicz_search_v3"
VERIFY_CPP = f"{ROOT}/verify_bruteforce"
VERIFY_PY = f"{ROOT}/scripts/verify_witness.py"
WIT_DIR = f"{ROOT}/witnesses"
STATUS_FILE = f"{ROOT}/frontier_results.json"

# Explicit (m, n, ub, seed_file) pairs using our densest discovered cores!
DIRECT_JOBS = [
    (15, 20, 146, f"{WIT_DIR}/z_15_19_136.txt"),
    (15, 20, 146, f"{WIT_DIR}/z_15_21_144.txt"),
    (14, 20, 137, f"{WIT_DIR}/z_14_21_136.txt"),
    (15, 23, 163, f"{WIT_DIR}/z_15_22_150.txt"),
    (16, 22, 167, f"{WIT_DIR}/z_15_22_150.txt"),
    (16, 23, 173, f"{WIT_DIR}/z_15_22_150.txt"),
    (14, 22, 147, f"{WIT_DIR}/z_15_22_150.txt"),
    (16, 20, 155, f"{WIT_DIR}/z_16_19_142.txt"),
    (16, 20, 155, f"{WIT_DIR}/z_16_21_152.txt"),
    (16, 19, 147, f"{WIT_DIR}/z_15_19_136.txt"),
]


def verify_both(path, m, n, ones):
    r1 = subprocess.run([VERIFY_CPP, path, str(m), str(n), str(ones)], capture_output=True, text=True)
    assert r1.returncode == 0, f"C++ verify failed: {r1.stderr}"
    r2 = subprocess.run(["python3", VERIFY_PY, path, str(m), str(n), str(ones)], capture_output=True, text=True)
    assert r2.returncode == 0, f"Py verify failed: {r2.stderr}"
    return r2.stdout.strip()


def main():
    results = json.load(open(STATUS_FILE))
    timeout_sec = 12.0
    for m, n, ub, seed in DIRECT_JOBS:
        key = f"{m},{n}"
        cur_k = results[key]["new_lb"]
        prev_lb = results[key]["prev_lb"]
        target = cur_k + 1
        while target <= ub:
            out_path = f"{WIT_DIR}/z_{m}_{n}_{target}.txt"
            cmd = [SEARCH, str(m), str(n), str(target), str(timeout_sec), out_path, seed]
            t0 = time.time()
            res = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            if res.returncode == 0 and os.path.exists(out_path):
                vinfo = verify_both(out_path, m, n, target)
                print(f"[PHASE 4 NEW!] Z({m},{n},3,3) >= {target} (orig={prev_lb}, +{target - prev_lb}, UB={ub}) in {dt:.2f}s | {vinfo}", flush=True)
                results[key]["new_lb"] = target
                results[key]["improvement"] = target - prev_lb
                results[key]["closed"] = (target == ub)
                results[key]["witness"] = out_path
                with open(STATUS_FILE, "w") as f:
                    json.dump(results, f, indent=2, sort_keys=True)
                seed = out_path
                target += 1
            else:
                print(f"[p4 stop] ({m},{n}) at {target - 1} (seed={os.path.basename(seed)})", flush=True)
                break

    # One final check: if (15,23) or (16,22) jumped, propagate to (16,23)!
    for m, n, ub, seed in [
        (16, 23, 173, results["16,22"]["witness"]),
        (16, 23, 173, results["15,23"]["witness"]),
    ]:
        key = f"{m},{n}"
        cur_k = results[key]["new_lb"]
        prev_lb = results[key]["prev_lb"]
        target = cur_k + 1
        while target <= ub:
            out_path = f"{WIT_DIR}/z_{m}_{n}_{target}.txt"
            cmd = [SEARCH, str(m), str(n), str(target), "15", out_path, seed]
            t0 = time.time()
            res = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            if res.returncode == 0 and os.path.exists(out_path):
                vinfo = verify_both(out_path, m, n, target)
                print(f"[PHASE 4 PROPAGATED!] Z({m},{n},3,3) >= {target} (orig={prev_lb}, +{target - prev_lb}, UB={ub}) in {dt:.2f}s | {vinfo}", flush=True)
                results[key]["new_lb"] = target
                results[key]["improvement"] = target - prev_lb
                results[key]["closed"] = (target == ub)
                results[key]["witness"] = out_path
                with open(STATUS_FILE, "w") as f:
                    json.dump(results, f, indent=2, sort_keys=True)
                seed = out_path
                target += 1
            else:
                break

    tot_gain = sum(v["improvement"] for v in results.values() if v["improvement"] > 0)
    print(f"\n=== PHASE 4 COMPLETE: Total cumulative improvement = +{tot_gain} ===", flush=True)


if __name__ == "__main__":
    main()
