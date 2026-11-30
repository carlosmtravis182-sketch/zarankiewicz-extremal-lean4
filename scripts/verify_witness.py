#!/usr/bin/env python3
"""Independent double-check verifier for K_{3,3}-free binary matrices (Zarankiewicz witnesses)."""
import hashlib
import itertools
import sys
from collections import Counter
from typing import Optional


def popcount(x: int) -> int:
    return bin(x).count("1")


def verify_file(path: str, exp_m: int, exp_n: int, exp_ones: Optional[int] = None):
    raw = open(path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    lines = [ln.strip() for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    assert len(lines) == exp_m, f"Expected {exp_m} rows, got {len(lines)}"
    for i, ln in enumerate(lines):
        assert len(ln) == exp_n, f"Row {i}: expected {exp_n} cols, got {len(ln)}"
        assert set(ln) <= {"0", "1"}, f"Row {i}: non-binary chars"

    grid = [[int(ch) for ch in ln] for ln in lines]
    ones = sum(sum(r) for r in grid)
    if exp_ones is not None:
        assert ones == exp_ones, f"Expected {exp_ones} ones, got {ones}"

    # Method 1: Row-triple bitmask popcount
    row_masks = [int(ln, 2) for ln in lines]
    for r1, r2, r3 in itertools.combinations(range(exp_m), 3):
        common = popcount(row_masks[r1] & row_masks[r2] & row_masks[r3])
        assert common <= 2, f"Method 1 FAIL: K33 on rows {(r1, r2, r3)} ({common} common cols)"

    # Method 2: Column-triple bitmask popcount (completely dual check!)
    col_masks = []
    for c in range(exp_n):
        mask = 0
        for r in range(exp_m):
            if grid[r][c]:
                mask |= (1 << r)
        col_masks.append(mask)
    for c1, c2, c3 in itertools.combinations(range(exp_n), 3):
        common = popcount(col_masks[c1] & col_masks[c2] & col_masks[c3])
        assert common <= 2, f"Method 2 FAIL: K33 on cols {(c1, c2, c3)} ({common} common rows)"

    rdegs = Counter(sum(r) for r in grid)
    cdegs = Counter(sum(grid[r][c] for r in range(exp_m)) for c in range(exp_n))
    print(f"PYTHON_DOUBLE_OK: {exp_m}x{exp_n} ones={ones} sha256={sha[:16]}... "
          f"rdegs={dict(sorted(rdegs.items(), reverse=True))} "
          f"cdegs={dict(sorted(cdegs.items(), reverse=True))}")
    return ones, sha


if __name__ == "__main__":
    if len(sys.argv) < 4:
        print("Usage: verify_witness.py <file> <m> <n> [expected_ones]")
        sys.exit(1)
    eo = int(sys.argv[4]) if len(sys.argv) >= 5 else None
    verify_file(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), eo)
