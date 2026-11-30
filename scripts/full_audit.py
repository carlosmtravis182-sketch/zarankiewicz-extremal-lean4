#!/usr/bin/env python3
"""
Hardened Triple-Pillar Independent Verification Audit for all Zarankiewicz z(m,n;3,3) LB + UB certificates:
  Step 0:   C++ incremental-evaluator self-test (zarankiewicz_search_v7 --self-test) + Lean/SHA generation
  Pillar 1: Standalone C++ 6-nested-loop brute-force checker (all 22 witnesses)
  Pillar 2: Standalone Python stdlib dual (row-triple & col-triple) checker + SHA256SUMS.txt & README.md audit
  Pillar 3: Official Lean 4.36.0 pure kernel compilation (ZERO warnings enforced!) + #print axioms audit
            (22 LB certificates + 14 tightened UB certificates + 16 general extremal graph theorems)
"""
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIR = os.path.join(ROOT, "lean")
VERIFY_CPP = os.path.join(ROOT, "verify_bruteforce" + (".exe" if os.name == "nt" else ""))
VERIFY_PY = os.path.join(ROOT, "scripts", "verify_witness.py")
V7_BIN = os.path.join(ROOT, "zarankiewicz_search_v7" + (".exe" if os.name == "nt" else ""))
STATUS_FILE = os.path.join(ROOT, "frontier_results.json")
SHA_FILE = os.path.join(ROOT, "witnesses", "SHA256SUMS.txt")
README_FILE = os.path.join(ROOT, "README.md")

ALLOWED_CONSTRUCTIVE = {"propext", "Quot.sound"}
ALLOWED_STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def resolve_lean_cmd():
    """Return a portable command prefix to invoke Lean 4 (e.g. ['lean'] or ['lake', 'env', 'lean'])."""
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin:
        if os.path.isfile(env_bin):
            return [env_bin]
        found = shutil.which(env_bin)
        if found:
            return [found]
        raise RuntimeError(f"LEAN_BIN is set to '{env_bin}', which was not found.")

    lean_bin = shutil.which("lean")
    if lean_bin:
        return [lean_bin]

    lake_bin = shutil.which("lake")
    if lake_bin:
        return [lake_bin, "env", "lean"]

    raise RuntimeError(
        "Could not find 'lean' or 'lake' on PATH (and LEAN_BIN is not set). "
        "Install Lean 4.36.0 via elan (https://github.com/leanprover/elan) or set LEAN_BIN."
    )


def resolve_witness_path(wpath: str) -> str:
    if os.path.isabs(wpath):
        return wpath
    return os.path.join(ROOT, wpath)


def ensure_cpp_verifier():
    """Ensure verify_bruteforce binary exists, compiling src/verify_bruteforce.cpp if needed."""
    if os.path.isfile(VERIFY_CPP):
        return VERIFY_CPP
    for cc in ("c++", "g++", "clang++"):
        cc_bin = shutil.which(cc)
        if cc_bin:
            src_cpp = os.path.join(ROOT, "src", "verify_bruteforce.cpp")
            res = subprocess.run(
                [cc_bin, "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", src_cpp, "-o", VERIFY_CPP],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"Failed to compile {src_cpp} with {cc_bin}:\n{res.stdout}\n{res.stderr}")
            return VERIFY_CPP
    raise RuntimeError(
        f"C++ verifier '{VERIFY_CPP}' not found and no C++ compiler (c++/g++/clang++) was found on PATH. "
        "Compile it manually via: g++ -std=c++20 -O3 -Wall -Wextra -Werror src/verify_bruteforce.cpp -o verify_bruteforce"
    )


def make_lean_env():
    env = os.environ.copy()
    existing = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{LEAN_DIR}{os.pathsep}{existing}" if existing else LEAN_DIR
    return env


def compile_lean_module(lean_cmd, lean_path: str, olean_path: str):
    env = make_lean_env()
    t0 = time.time()
    res = subprocess.run(
        lean_cmd + ["-o", olean_path, lean_path],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.time() - t0
    if res.returncode != 0:
        raise RuntimeError(f"Lean compilation FAILED for {lean_path}:\n{res.stdout}\n{res.stderr}")
    # Enforce ZERO warnings / clean kernel compilation
    if res.stdout.strip() or res.stderr.strip():
        raise RuntimeError(f"Lean compilation emitted WARNINGS/OUTPUT for {lean_path}:\n{res.stdout}\n{res.stderr}")
    return os.path.basename(lean_path), dt


def verify_sha_and_readme(results, with_witness):
    # 1. Verify witnesses/SHA256SUMS.txt matches exact SHA-256 of every witness on disk
    sha_map = {}
    with open(SHA_FILE, encoding="utf-8") as f:
        for ln in f:
            ln = ln.strip()
            if not ln:
                continue
            digest, rel = ln.split(None, 1)
            rel = rel.strip().replace("\\", "/")
            sha_map[rel] = digest
    assert len(sha_map) == len(with_witness), f"SHA256SUMS count mismatch: {len(sha_map)} vs {len(with_witness)}"
    for v in with_witness:
        wpath = resolve_witness_path(v["witness"])
        rel = os.path.relpath(wpath, ROOT).replace("\\", "/")
        with open(wpath, "rb") as wf:
            actual = hashlib.sha256(wf.read()).hexdigest()
        assert rel in sha_map, f"Missing {rel} in SHA256SUMS.txt"
        assert sha_map[rel] == actual, f"SHA-256 mismatch for {rel}: {sha_map[rel]} != {actual}"

    # 2. Verify README.md table rows match frontier_results.json & SHA256SUMS.txt
    with open(README_FILE, encoding="utf-8") as rf:
        readme = rf.read()
    for v in with_witness:
        m, n, lb, ub = v["m"], v["n"], v["new_lb"], v["ub"]
        wpath = resolve_witness_path(v["witness"])
        rel = os.path.relpath(wpath, ROOT).replace("\\", "/")
        prefix = sha_map[rel][:12]
        pat = (
            rf"\|\s*\$?\({m},\s*{n}\)\$?\s*\|[^|]+\|\s*\*\*{lb}\*\*\s*\|[^|]+\|"
            rf"\s*(?:\*\*)?{ub}(?:\*\*)?\\?\*?\s*\|\s*{ub - lb}\s*\|[^|]+\|\s*`{prefix}`\s*\|"
        )
        assert re.search(pat, readme), f"README.md table mismatch for ({m},{n}) LB={lb} UB={ub} sha={prefix}"


def main():
    t_start = time.time()
    py_exe = sys.executable
    lean_cmd = resolve_lean_cmd()
    ensure_cpp_verifier()

    print("=== STEP 0: C++ Solver Self-Test + Generating Lean 4 Modules & SHA-256 Manifest ===", flush=True)
    if os.path.exists(V7_BIN):
        rst = subprocess.run([V7_BIN, "--self-test"], cwd=ROOT, capture_output=True, text=True)
        assert rst.returncode == 0, f"v7 self-test FAILED: {rst.stderr}"
        print(f"  [OK] {rst.stdout.strip()}", flush=True)

    rgen_ub = subprocess.run(
        [py_exe, os.path.join(ROOT, "scripts", "generate_upper_lean.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    assert rgen_ub.returncode == 0, f"UB generator failed: {rgen_ub.stderr}"
    print(f"  {rgen_ub.stdout.strip()}", flush=True)

    rgen = subprocess.run(
        [py_exe, os.path.join(ROOT, "scripts", "generate_lean_proofs.py")],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    assert rgen.returncode == 0, f"LB generator failed: {rgen.stderr}"
    print(f"  {rgen.stdout.strip()}", flush=True)

    with open(STATUS_FILE, encoding="utf-8") as sf:
        results = json.load(sf)
    with_witness = sorted(
        [v for v in results.values() if v.get("witness") and os.path.exists(resolve_witness_path(v["witness"]))],
        key=lambda x: (x["m"], x["n"]),
    )
    ub_improved = sorted(
        [v for v in results.values() if v.get("ub_improvement", 0) > 0],
        key=lambda x: (x["m"], x["n"]),
    )

    print(
        f"\n=== PILLAR 1 & 2: C++ 6-Loop Brute Force + Python Dual Checker + SHA256/README Audit ({len(with_witness)} witnesses) ===",
        flush=True,
    )
    for v in with_witness:
        m, n, k = v["m"], v["n"], v["new_lb"]
        wpath = resolve_witness_path(v["witness"])
        assert k <= v["ub"], f"LB > UB on ({m},{n})!"
        r1 = subprocess.run([VERIFY_CPP, wpath, str(m), str(n), str(k)], cwd=ROOT, capture_output=True, text=True)
        assert r1.returncode == 0, f"PILLAR 1 FAILED on {wpath}: {r1.stderr}"
        r2 = subprocess.run([py_exe, VERIFY_PY, wpath, str(m), str(n), str(k)], cwd=ROOT, capture_output=True, text=True)
        assert r2.returncode == 0, f"PILLAR 2 FAILED on {wpath}: {r2.stderr}"
    verify_sha_and_readme(results, with_witness)
    print(
        f"  [OK] All {len(with_witness)} witnesses PASSED Pillar 1 (C++ 6-loop), Pillar 2 (Python dual), SHA256SUMS.txt, and README.md consistency.",
        flush=True,
    )

    print(f"\n=== PILLAR 3: Official Lean 4.36.0 Pure Kernel Verification via {' '.join(lean_cmd)} (ZERO warnings enforced!) ===", flush=True)
    for mod in ["ZarankiewiczCore", "ZarankiewiczUpper", "ZarankiewiczZ23Exact", "ZarankiewiczZ23Cert"]:
        name, dt = compile_lean_module(lean_cmd, os.path.join(LEAN_DIR, f"{mod}.lean"), os.path.join(LEAN_DIR, f"{mod}.olean"))
        print(f"  [OK] {name} kernel-verified (0 warnings) in {dt:.2f}s", flush=True)

    light_certs = ["Cert_9_12", "Cert_13_10", "Cert_13_13", "Cert_12_10"]
    heavy_certs = ["Cert_15_11", "Cert_14_13"]
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        futs = [
            ex.submit(
                compile_lean_module,
                lean_cmd,
                os.path.join(LEAN_DIR, "Z23Certs", f"{c}.lean"),
                os.path.join(LEAN_DIR, "Z23Certs", f"{c}.olean"),
            )
            for c in light_certs
        ]
        for fut in concurrent.futures.as_completed(futs):
            nm, dt = fut.result()
            print(f"  [OK] Z23Certs/{nm} kernel-verified (0 warnings) in {dt:.2f}s", flush=True)
    for c in heavy_certs:
        nm, dt = compile_lean_module(
            lean_cmd,
            os.path.join(LEAN_DIR, "Z23Certs", f"{c}.lean"),
            os.path.join(LEAN_DIR, "Z23Certs", f"{c}.olean"),
        )
        print(f"  [OK] Z23Certs/{nm} kernel-verified (0 warnings) in {dt:.2f}s", flush=True)

    name, dt = compile_lean_module(
        lean_cmd,
        os.path.join(LEAN_DIR, "ZarankiewiczUpperCerts.lean"),
        os.path.join(LEAN_DIR, "ZarankiewiczUpperCerts.olean"),
    )
    print(f"  [OK] {name} kernel-verified (0 warnings) in {dt:.2f}s", flush=True)

    jobs = [
        (
            os.path.join(LEAN_DIR, "Witnesses", f"Z_{v['m']}_{v['n']}.lean"),
            os.path.join(LEAN_DIR, "Witnesses", f"Z_{v['m']}_{v['n']}.olean"),
        )
        for v in with_witness
    ]

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(compile_lean_module, lean_cmd, lp, op) for lp, op in jobs]
        for fut in concurrent.futures.as_completed(futs):
            nm, dt = fut.result()
            print(f"  [OK] {nm} kernel-verified (0 warnings) in {dt:.2f}s", flush=True)

    env = make_lean_env()
    t0 = time.time()
    res = subprocess.run(
        lean_cmd + [os.path.join(LEAN_DIR, "ZarankiewiczFrontier.lean")],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.time() - t0
    assert res.returncode == 0, f"ZarankiewiczFrontier.lean FAILED:\n{res.stdout}\n{res.stderr}"
    assert not res.stderr.strip(), f"ZarankiewiczFrontier.lean emitted stderr warnings:\n{res.stderr}"
    print(f"\n  [OK] ZarankiewiczFrontier.lean verified (0 warnings) in {dt:.2f}s. Auditing #print axioms:", flush=True)

    axiom_lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
    expected_count = len(with_witness) + len(ub_improved) + 16
    assert len(axiom_lines) == expected_count, f"Expected {expected_count} axiom lines, got {len(axiom_lines)}"

    for ln in axiom_lines:
        print(f"    {ln}", flush=True)
        if "does not depend on any axioms" in ln:
            continue
        m_ax = re.search(r"depends on axioms: \[(.*)\]", ln)
        assert m_ax, f"Unexpected axiom line format: {ln}"
        axs = {x.strip() for x in m_ax.group(1).split(",") if x.strip()}
        limit = ALLOWED_CONSTRUCTIVE if "Zarankiewicz.Witnesses." in ln else ALLOWED_STANDARD
        forbidden = axs - limit
        assert not forbidden, f"FORBIDDEN AXIOM DETECTED in {ln}: {forbidden}"

    tot_lb = sum(v["improvement"] for v in results.values() if v["improvement"] > 0)
    tot_ub = sum(v.get("ub_improvement", 0) for v in results.values())
    tot = time.time() - t_start
    print(f"\n=== TRIPLE-PILLAR AUDIT 100% PASSED (ZERO WARNINGS) in {tot:.2f}s ===", flush=True)
    print(
        f"Verified {len(with_witness)} LB certificates (+{tot_lb} edges vs mid-2026 baseline; axioms <= {sorted(ALLOWED_CONSTRUCTIVE)}),",
        flush=True,
    )
    print(
        f"{len(ub_improved)} tightened UB certificates (-{tot_ub} edges vs mid-2026 baseline; axioms <= {sorted(ALLOWED_STANDARD)}), and 16 general extremal theorems",
        flush=True,
    )
    print(f"(ZERO warnings, ZERO sorryAx, ZERO Lean.ofReduceBool).", flush=True)


if __name__ == "__main__":
    main()
