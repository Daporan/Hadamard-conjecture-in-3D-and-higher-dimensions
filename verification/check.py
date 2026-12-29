"""Independent finite checks for the all-order construction.

Only the integer input data are shared with the proof. In particular this
script does not use Lean's multiplier orbits or its masks for small orders.
It also does not import the Python constructor. Run with Python 3.10+.
"""

from __future__ import annotations

import json
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = json.loads((ROOT / "construction" / "witnesses.json").read_text())
DYADIC = {15: (7, 1), 39: (19, 1), 55: (27, 1), 111: (27, 2),
          119: (59, 1), 143: (71, 1), 455: (227, 1), 767: (383, 1)}
CYCLIC = {21, 33, 35, 57, 65, 77, 91, 93, 165, 253, 273}
CAP = 1_000_000


def check(ok, *message):
    if not ok:
        raise ValueError(message)


def sign(x):
    return 1 - 2 * (x % 2)


def words():
    """Verify every nonzero aperiodic lag directly."""
    def decode(size, a):
        check(0 <= a < (1 << size), size, a)
        return [sign(a >> i) for i in range(size)]

    def test(seq):
        for lag in range(1, max(map(len, seq))):
            total = sum(x * y for w in seq for x, y in zip(w, w[lag:]))
            check(total == 0, "aperiodic lag", lag, seq, total)

    for n, a, b in [(1, 0, 0), (10, 172, 772), (26, 2534680, 60622224)]:
        test([decode(n, a), decode(n, b)])
    for f, g, h in [([1, 1, -1], [1, 0, 1], [0, 1, 0]),
                    ([1, 1, 1, -1, 1], [1, 0, 0, 0, -1], [0, 1, 1, -1, 0])]:
        test([f, g, h])
        for a, b, c in zip(g, h, reversed(g)):
            check(a*a + b*b == c*c + b*b == 1, "normal support")
    check(len(DATA["base_sequences"]) == 20)
    for key, t in DATA["base_sequences"].items():
        i = int(key)
        check(len(t) == 4)
        test([decode(i + (k < 2), x) for k, x in enumerate(t)])
    print("3 Golay pairs, 2 additional normal sequences and 20 base sequences passed.")


def tables():
    """Verify the complete tables, testing shifts in all three directions."""
    check(set(map(int, DATA["cyclic_rows"])) == CYCLIC)
    count = 0
    for name, encoded in DATA["cyclic_rows"].items():
        n = int(name)
        rows = [int(x, 16) for x in encoded]
        check(len(rows) == n and rows[0] == 0, n, "row zero")
        mask = (1 << n) - 1
        for i, row in enumerate(rows):
            check(0 <= row <= mask and row & (1 | (1 << i)) == 0, n, i, "axes")
            if i:
                check(n - 2 * row.bit_count() == 1, n, i, "row sum")
        for t in range(1, n):
            for h, k in [(t, 0), (0, t), (t, t)]:
                different = 0
                for i, row in enumerate(rows):
                    z = rows[(i + h) % n]
                    shifted = (z >> k) | ((z << (n - k)) & mask)
                    different += (row ^ shifted).bit_count()
                check(n*n - 2*different == 1, n, h, k)
                count += 1
    print(f"{len(CYCLIC)} cyclic tables passed all {count:,} nonzero shift tests.")


def bit_templates():
    origin = (96, 72, 40)
    six = [(78, 78, 202), (29, 92, 29), (114, 58, 58),
           (249, 249, 125), (163, 163, 163), (228, 197, 228)]

    def block(t):
        return [[sign(n >> i) for i in range(8)] for n in t]

    def minus(t, u):
        return [[x - y for x, y in zip(r, s)] for r, s in zip(t, u)]

    def dot(d, x, y, a, b):
        return sum(x[i | (a << d)] * y[i | (b << d)]
                   for i in range(8) if not i & (1 << d))

    v = block(origin)
    ts = list(map(block, six))
    w = minus(v, block((0, 0, 0)))
    for i, j in product(range(3), range(8)):
        check(sum(t[i][j] for t in ts) == w[i][j], "total", i, j)
    for d, a, b in product(range(3), range(2), range(2)):
        delta = 4 * (a == b)

        def loss(u):
            x, y = u[0], u[1 if d == 1 else 2]
            return dot(d, x, y, a, b) + dot(d, y, x, a, b) - delta

        for u in [v] + ts:
            for x in u:
                check(dot(d, x, x, a, b) == delta, "block", d, a, b)
            if a != b:
                check(loss(u) == 0, "opposite bits", d)
        check(loss(v) == loss(ts[d]) == 0, "distinguished block", d)
        check(sum(map(loss, ts)) == 3 * delta, "aggregate loss", d)
        l, r = minus(v, ts[d]), minus(w, ts[d])
        for z in l:
            check(dot(d, z, [1]*8, a, b) == 2, "difference row sum", d, a)
        for i, j in product(range(3), repeat=2):
            check(dot(d, l[i], l[j], a, b) == dot(d, r[i], r[j], a, b),
                  "mixed identity", d, a, b, i, j)
    print("All six projective templates passed the entry and Gram identities.")


def small_arrays():
    def ternary(x, y, i, j):
        l = (x == 0, y == 0, x == y, (x + y) % 3 == 0)[2*i + j]
        return sign(i*j + l)

    domain = list(product(range(3), range(3), range(2), range(2)))
    for a, b, c, d in domain:
        value = sum(ternary(x, y, i, j) * ternary((x+a) % 3, (y+b) % 3, i^c, j^d)
                    for x, y, i, j in domain)
        check(value == (0 if a or b or c or d else 36), "ternary shift", a, b, c, d)
    t = [(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    e = [(0, 0, 0, 0), (0, 1, 2, 1), (0, 2, 0, 2), (0, 1, 1, 0)]
    offsets = {tuple((a+b+q*c) % 3 for a, b, c in zip(x, y, (1, 0, -1, 0)))
               for x, y, q in product(t, e, range(2))}
    check(len(offsets) == 32, "four-letter key")

    def mult(a, x):
        return sign((a & x).bit_count() + (a // 2)*(x % 2))

    for a, b, x, y in product(range(4), repeat=4):
        def inner(i, j):
            return mult(a, i)*mult(b, j)*((a ^ i) == (b ^ j))
        check(inner(x, y) + inner(y, x) == 2*(x == y and a == b), "quaternion")
    for b in range(2):
        def tile(i, j):
            return sign(i + b*i + (i+b)*j)
        check(sum(tile(0, j)*tile(1, j) for j in range(2)) == 0, "tile rows")
        check(sum(tile(i, 0)*tile(i, 1) for i in range(2)) == 0, "tile columns")
        for a in range(2):
            check(sum(tile(i, j)*sign(i*j + j*a + a*i)
                      for i, j in product(range(2), repeat=2)) == 0, "tile versus cube")
            check(sum(tile(i, j)*sign(i+a*i+(i+a)*j)
                      for i, j in product(range(2), repeat=2)) == 4*(a == b), "tiles")
    print("The 36-point array, ternary offsets, quaternion signs and binary tiles passed.")


def golay(k):
    return {0} | {u << j for u in (1, 10, 26, 100, 260) for j in range(k)}


def products(k, cutoff):
    g = golay(k)
    lengths = {b+c for b, c in product(g, repeat=2) if b+c <= cutoff}
    return {(2*a+1)*l for a in g for l in lengths if (2*a+1)*l <= cutoff}


def length_check():
    for limit, first, final_unit in [(15_000, 14, False), (500_000, 19, True)]:
        a = products(first, limit-1)
        b = products(14, limit-1)
        bits = sum(1 << x for x in a)
        if final_unit:
            bits |= bits << 1
        all_lengths = 0
        target = (1 << limit) - 1
        for i in sorted(b):
            all_lengths |= bits << i
            if (all_lengths & target) == target:
                break
        check((all_lengths & target) == target, limit, "word interval")
        expected = (2259, 2259, 289) if limit == 15_000 else (12502, 11976, 10370)
        check((len(a), len(b), i) == expected, "word coverage counts", limit)
        print(f"Length sets below {limit:,} have sizes {len(a):,} and {len(b):,}. Last shift {i:,}.")
        print(f"Every length below {limit:,} is attainable with {8 + int(final_unit)} directions.")


def prime_powers(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = b"\0" * ((limit-p*p)//p + 1)
    pp = prime[:]
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            t = p*p
            while t <= limit:
                pp[t] = 1
                t *= p
    return prime, pp


def finite():
    prime, pp = prime_powers(2 * CAP)
    for n, (q, r) in DYADIC.items():
        check(pp[q] and q % 4 == 3 and n+1 == (q+1) << r, n, "skew doubling")
    s = products(16, 50_000)
    s |= {(2*a+1)*d for a in golay(16) | {3, 5}
          for d in (2*int(i)+1 for i in DATA["base_sequences"]) if (2*a+1)*d <= 50_000}
    # Matrix orders, indexed by a quarter of the order.
    z = {t << j for t in s if t for j in range(4) if (t << j) <= 50_000}
    for p in range(3, 200_000, 2):
        if prime[p]:
            for j in range(5):
                h = (p+1) << j
                if h <= 200_000 and h % 4 == 0:
                    z.add(h//4)
    check((len(s), len(z)) == (4835, 24391), "finite length and order counts")
    print(f"{len(s):,} four-direction lengths including zero, {len(z):,} matrix orders.")
    check(len({v % 729 for v in range(240, 4097) if 4*v in z}) == 729, "grid 9")
    check(len({(512*t) % 6561 for t in range(63, 6624)}) == 6561, "grid 27")
    for m, l, b, low, high, threshold in [
            (9, 16, 46, 3840, 65536, 3_145_728),
            (27, 64, 103, 32000, 3392000, 356_160_000)]:
        check(m <= l <= 3*m and 9*m*m <= l*b)
        check(8*(b+2)*high <= 3*low*low and (b+2)*high == threshold)
    print("Both grids cover every residue. Their scaling bounds hold.")

    hit = bytearray(CAP)
    zs = sorted(z)
    vs = [t//4 for t in zs if t % 4 == 0]
    for g, step, pool in [(81, 8, zs), (729, 32, vs)]:
        for u in range(1, (CAP-1)//g+1, 2):
            if g == 81 and u not in s:
                continue
            start = bisect_left(pool, isqrt((4*g*u//3-1)//((step//2)**2)) + 1)
            end = bisect_right(pool, min(4*u, (CAP-1-g*u)//step))
            for t in pool[start:end]:
                hit[g*u + step*t] = 1
    gaps = [n for n in range(1, CAP, 2) if not hit[n]]
    print(f"The two additive families cover {sum(hit):,} odd half-orders below {CAP:,}.")
    stock = CYCLIC | set(DYADIC)
    count = Counter()
    for n in gaps:
        if n == 1:
            count["unit"] += 1
        elif n % 9 == 0:
            count["multiple of nine"] += 1
        elif pp[n]:
            count["prime power"] += 1
        elif pp[2*n-1]:
            count["symmetric conference"] += 1
        elif n in stock:
            count["starting table"] += 1
        else:
            for p in range(2, isqrt(n)+1):
                if n % p:
                    continue
                q = n//p
                if q >= 17 and pp[q] and pp[p]:
                    count["two prime powers"] += 1
                    break
            else:
                check(any(n % p == 0 and n//p >= 17 and pp[n//p] for p in stock),
                      "uncovered", n)
                count["starting table times a prime power"] += 1
    check(len(gaps) == sum(count.values()) == 808 and max(gaps) == 369095,
          "gap count", len(gaps), max(gaps))
    expected = {"unit": 1, "multiple of nine": 79, "prime power": 269,
                "symmetric conference": 142, "starting table": 13,
                "two prime powers": 256, "starting table times a prime power": 48}
    check(count == expected, "classification counts", count)
    print(f"The other {len(gaps)} half-orders have maximum {max(gaps):,}.")
    for name, number in expected.items():
        print(f"  {number:3}  {name}")
    print("No uncovered odd half-order below one million.")


if __name__ == "__main__":
    words()
    tables()
    bit_templates()
    small_arrays()
    length_check()
    finite()
