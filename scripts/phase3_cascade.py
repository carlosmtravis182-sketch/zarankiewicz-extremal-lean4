#!/usr/bin/env python3
"""Phase 3: Cross-seeded cascade push on the highest-upside Zarankiewicz cells."""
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

TARGETS = [
    # High-upside cells around the new 15x22=150 core & big remaining gaps
    (15, 23, 163),
    (16, 22, 167),
    (16, 23, 173),
    (14, 23, 153),
    (14, 20, 137),
    (14, 21, 143),
    (15, 20, 146),
    (15, 21, 153),
    (16, 19, 147),
    (16, 20, 155),
    (16, 21, 162),
    (16, 18, 140),
    (13, 20, 128),
    (13, 21, 134),
    (13, 23, 143),
    (14, 19, 130),
    (14, 22, 147),
    (15, 19, 139),
]


def best_witness(m, n):
    best_k, best_p = -1, ""
    prefix = f"z_{m}_{n}_"
    for fn in os.listdir(WIT_DIR):
        if fn.startswith(prefix) and fn.endswith(".txt"):
            try:
                k = int(fn[len(prefix):-4])
                if k > best_k:
                    best_k, best_p = k, os.path.join(WIT_DIR, fn)
            except ValueError:
                pass
    return best_k, best_p


def best_seed_for(m, n):
    # Consider ALL 4 neighbors (m-1,n), (m,n-1), (m+1,n), (m,n+1) plus self
    # Rank by estimated density / closeness
    cands = []
    for dm, dn in [(0, -1), (-1, 0), (0, 1), (1, 0), (0, 0)]:
        k, p = best_witness(m + dm, n + dn)
        if p:
            # Prefer a smaller neighbor if its density is very high, or larger neighbor if deletion is huge
            score = k - (6 if dm == 1 or dn == 1 else 0) + (4 if (m + dm == 15 and n + dn == 22) else 0)
            cands.append((score, p))
    if not cands:
        return ""
    cands.sort(reverse=True)
    return cands[0][1]


def verify_both(path, m, n, ones):
    r1 = subprocess.run([VERIFY_CPP, path, str(m), str(n), str(ones)], capture_output=True, text=True)
    assert r1.returncode == 0, f"C++ verify failed: {r1.stderr}"
    r2 = subprocess.run(["python3", VERIFY_PY, path, str(m), str(n), str(ones)], capture_output=True, text=True)
    assert r2.returncode == 0, f"Py verify failed: {r2.stderr}"
    return r2.stdout.strip()


def main():
    results = json.load(open(STATUS_FILE))
    timeout_sec = 20.0
    print("=== Phase 3: Cross-Seeded Cascade Push (20s/target) ===", flush=True)
    for m, n, ub in TARGETS:
        key = f"{m},{n}"
        cur_k, _ = best_witness(m, n)
        prev_lb = results[key]["prev_lb"]
        src = results[key]["prev_source"]
        target = cur_k + 1
        while target <= ub:
            out_path = f"{WIT_DIR}/z_{m}_{n}_{target}.txt"
            seed = best_seed_for(m, n)
            cmd = [SEARCH, str(m), str(n), str(target), str(timeout_sec), out_path]
            if seed:
                cmd.append(seed)
            t0 = time.time()
            res = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            if res.returncode == 0 and os.path.exists(out_path):
                vinfo = verify_both(out_path, m, n, target)
                print(f"[PHASE 3 NEW!] Z({m},{n},3,3) >= {target} (orig={prev_lb}, +{target - prev_lb}, UB={ub}) in {dt:.2f}s | {vinfo}", flush=True)
                results[key]["new_lb"] = target
                results[key]["improvement"] = target - prev_lb
                results[key]["closed"] = (target == ub)
                results[key]["witness"] = out_path
                with open(STATUS_FILE, "w") as f:
                    json.dump(results, f, indent=2, sort_keys=True)
                target += 1
            else:
                print(f"[p3 stop] ({m},{n}) at {target - 1} (failed {target} in {dt:.1f}s)", flush=True)
                break

    print("\n=== PHASE 3 FINAL TABLE ===", flush=True)
    tot_gain = 0
    for k in sorted(results.keys(), key=lambda x: tuple(map(int, x.split(",")))):
        v = results[k]
        if v["improvement"] > 0:
            tot_gain += v["improvement"]
            print(f"  Z({v['m']},{v['n']},3,3) >= {v['new_lb']}  (prev={v['prev_lb']} [{v['prev_source']}], +{v['improvement']}, UB={v['ub']}, gap={v['ub']-v['new_lb']})")
    print(f"Total cumulative edge-bound improvement: +{tot_gain}", flush=True)


if __name__ == "__main__":
    main()
