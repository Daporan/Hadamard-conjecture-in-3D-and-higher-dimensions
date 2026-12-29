"""Exhaustively check whole cubes, including the three examples in the guide.

This optional test is for the Python implementation. Checking side 518
requires a few minutes and several hundred megabytes of memory.
"""

from __future__ import annotations

import hashlib
import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from construction import array, parameters


def planes(a: bytes, n: int, axis: int):
    for i in range(n):
        if axis == 0:
            s = a[i*n*n:(i+1)*n*n]
        elif axis == 1:
            s = b"".join(a[k:k+n] for k in range(i*n, n**3, n*n))
        else:
            s = a[i::n]
        yield int.from_bytes(s, "little")


def test(n: int):
    get = array(n)
    encode = {-1: 1, 1: 0}
    print(f"Side {n}. {parameters(n)[0].describe()}.", flush=True)
    a = bytes(encode[get(i, j, k)] for i, j, k in product(range(n), repeat=3))
    print("SHA-256", hashlib.sha256(a).hexdigest(), flush=True)
    count = 0
    for axis in range(3):
        packed = list(planes(a, n, axis))
        for i, j in combinations(range(n), 2):
            distance = (packed[i] ^ packed[j]).bit_count()
            if 2*distance != n*n:
                raise ArithmeticError(f"side {n}, axis {axis}, planes {i},{j}, distance {distance}")
            count += 1
        del packed
    print(f"All {count:,} comparisons passed with {n*n//2:,} agreements each.", flush=True)


if __name__ == "__main__":
    for side in list(map(int, sys.argv[1:])) or [6, 210, 306, 518]:
        test(side)
