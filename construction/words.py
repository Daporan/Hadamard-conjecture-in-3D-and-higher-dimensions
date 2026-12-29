"""Random access to words on signed basis vectors.

A signed integer ±(j+1) denotes ±e_j. Words are functions of a zero-based
position. We never materialize words of length comparable to the input side.
"""

from __future__ import annotations

import json
from bisect import bisect_right
from functools import cache, lru_cache
from pathlib import Path
from typing import Callable

Word = Callable[[int], int]
Pair = Callable[[int], tuple[int, int]]
SEEDS = (1, 10, 26, 100, 260)
BINARY = {1: (0, 0), 10: (172, 772), 26: (2534680, 60622224)}
NORMAL = {3: ((1, 1, -1), (1, 0, 1), (0, 1, 0)),
          5: ((1, 1, 1, -1, 1), (1, 0, 0, 0, -1), (0, 1, 1, -1, 0))}


@cache
def data() -> dict:
    return json.loads(Path(__file__).with_name("witnesses.json").read_text())


def parity(k: int) -> int:
    return 1 - 2 * (k & 1)


def rotate(v: tuple[int, int]) -> tuple[int, int]:
    return v[1], -v[0]


def binary(a: int, b: int) -> Pair:
    def get(i):
        return parity(a >> i), parity(b >> i)
    return get


@lru_cache(maxsize=256)
def golay(n: int) -> Pair:
    """The five initial lengths and all their doublings, with the empty pair."""
    if n == 0:
        def empty(_):
            raise IndexError("empty pair")
        return empty
    # Prefer the smallest seed to give a deterministic choice of pair.
    for seed in SEEDS:
        t, r = divmod(n, seed)
        if not r and not t & (t-1):
            break
    else:
        raise ValueError(f"{n} is outside the Golay catalog")
    if seed in BINARY:
        base = binary(*BINARY[seed])
    else:
        # Turyn product of length 10 and either 10 or 26.
        inner = seed//10
        outer_pair, inner_pair = golay(10), golay(inner)

        def base(i):
            j, k = divmod(i, inner)
            x, y = outer_pair(j)
            u, v = inner_pair(k) if x == y else rotate(inner_pair(inner-1-k))
            return x*u, x*v
    if t == 1:
        return base

    def doubled(i):
        # Repeated (U,V) -> (U||V, U||-V). The digits above the
        # low digit contribute one sign per adjacent pair of ones.
        j, k = divmod(i, seed)
        s = parity((j & (j >> 1)).bit_count())
        x = base(k)[j & 1] * s
        return x, x * parity(int(j >= t//2))
    return doubled


def catalog(k: int) -> list[int]:
    return sorted({0} | {u << j for u in SEEDS for j in range(k)})


@cache
def recipes(k: int, cap: int, extras: bool = False) -> dict[int, tuple[int, int, int]]:
    """One (outer length, b, c) per length. A negative c marks a base witness."""
    g = catalog(k)
    sums = {}
    for b in g:
        for c in g:
            if b+c > cap:
                break
            sums.setdefault(b+c, (b, c))
    out = {}
    for a in g:
        for t, (b, c) in sums.items():
            n = (2*a+1)*t
            if n <= cap:
                out.setdefault(n, (a, b, c))
    if extras:
        for a in g + list(NORMAL):
            for j in map(int, data()["base_sequences"]):
                n = (2*a+1)*(2*j+1)
                if n <= cap:
                    out.setdefault(n, (a, j+1, -1-j))
    return out


def _letter(plane: int, x: int, y: int) -> int:
    """Use (1,1) and (1,-1) as the two directions of each plane."""
    return x * (1 + 2*plane + (x != y))


def yang(a: int, b: int, c: int) -> Word:
    """Yang multiplication. A negative c tags the BS(j+1,j) of index j=-1-c."""
    if c < 0:
        c = -1-c
        p, q, r, s = data()["base_sequences"][str(c)]
        first, second = binary(p, q), binary(r, s)
    else:
        first, second = golay(b), golay(c)

    if a in NORMAL:
        f, g, h = NORMAL[a]

        def outer(i):
            return f[i], g[i], h[i]
    else:
        pair = golay(a)

        def outer(i):
            x, y = pair(i)
            return x, y, 0

    length = b+c

    def get(index):
        block, j = divmod(index, length)
        i, plane = divmod(block, 2)
        if i == a:
            if j < b:
                return _letter(0, *rotate(first(b-1-j)))
            return _letter(1, *rotate(second(length-1-j)))
        p, q, h1 = outer(i)
        pr, qr, hr = outer(a-1-i)
        if j < b:
            x, y = first(j)
            if not plane:
                return _letter(0, pr*x, pr*y)
            return _letter(1, qr*x - h1*y, hr*x + q*y)
        x, y = second(j-b)
        if not plane:
            return _letter(0, q*x + h1*y, qr*y - hr*x)
        return _letter(1, -p*x, -p*y)

    return get


def _split(n, directions):
    if directions == 8:
        # Last shifts needed in the two finite covers of Section 9.
        large, small = recipes(14, 14_999), recipes(14, 289)
    else:
        large, small = recipes(19, 499_999), recipes(14, 10_370)
    for i, recipe in small.items():
        for last in range(directions-7):
            j = n-i-last
            if j in large:
                return i, j, recipe, large[j]
    raise ArithmeticError(f"word missing at {n} in {directions} directions")


def _two(pair):
    def get(i):
        return _letter(0, *pair(i))
    return get


@lru_cache(maxsize=128)
def word(n: int, directions: int) -> Word:
    """Construct a word for one of the length guarantees in the paper."""
    if n < 0:
        raise ValueError("negative word length")
    if directions == 4:
        return yang(*recipes(16, 50_000, True)[n])
    if directions == 8 and n >= 15_000:
        raise ValueError("length outside the eight-direction bound")
    if directions != 8 and (directions < 9 or directions % 2 == 0):
        raise ValueError("expected 4, 8 or an odd number of at least 9 directions")
    ends, offsets, pieces = [], [], []
    total = used = 0

    def append(length, colors, get):
        nonlocal total, used
        if length:
            total += length
            ends.append(total)
            offsets.append(used)
            pieces.append(get)
        used += colors

    while n >= 500_000:
        if directions - used < 11:
            raise ValueError("insufficient directions")
        s = 1 << (n.bit_length() - 5)
        t = max(i*s for i in (16, 20, 26) if i*s <= n)
        append(t, 2, _two(golay(t)))
        n -= t
    k = 8 if directions == 8 else 9
    i, j, small, large = _split(n, k)
    append(i, 4, yang(*small))
    append(j, 4, yang(*large))
    if n > i+j:
        append(1, 1, lambda _: 1)

    def get(index):
        if not 0 <= index < total:
            raise IndexError(index)
        u = bisect_right(ends, index)
        x = pieces[u](index - (ends[u-1] if u else 0))
        return x + offsets[u] if x > 0 else x - offsets[u]
    return get
