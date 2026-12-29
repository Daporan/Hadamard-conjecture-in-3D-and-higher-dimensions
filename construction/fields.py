"""The small half-orders handled by conference matrices and finite geometry."""

from __future__ import annotations

from functools import lru_cache

from .matrices import conference, field, paley
from .orders import SKEW
from .words import data, parity, word

ORIGIN = (96, 72, 40)
DIRECTIONS = ((78, 78, 202), (29, 92, 29), (114, 58, 58),
              (249, 249, 125), (163, 163, 163), (228, 197, 228))


def symmetric(q: int):
    """The symmetric conference construction at side q+1."""
    c = conference(q)

    def get(i, j, k):
        if i == j == k:
            return -1
        if i == j or j == k or k == i:
            return 1
        return c(i, j)*c(i, k)*c(j, k)
    return get


def physical(n: int):
    """P(i,j,k) in the proof. In Lean this is S(i,k,j)."""
    if str(n) in data()["cyclic_rows"]:
        rows = [int(x, 16) for x in data()["cyclic_rows"][str(n)]]

        def cyclic(i, j, k):
            return parity(rows[(i-k) % n] >> ((j-k) % n))
        return cyclic

    q, e = SKEW.get(n, (n, 0))
    c = conference(q, e)

    @lru_cache(maxsize=4096)
    def core(i, j):
        return c(i+1, 0)*c(i+1, j+1)*c(0, j+1)

    def by_core(i, j, k):
        if i == j or i == k:
            return 1
        return core(i, k)*core(i, j)
    return by_core


def _type(i, j, k):
    return 2 if i != k else int(j != k)


def _split(i, j, k):
    return i//2, j//2, k//2, i % 2 + 2*(j % 2) + 4*(k % 2)


def table(n: int):
    p = physical(n)

    def get(x, y, z):
        i, j, k, bit = _split(x, y, z)
        return p(i, j, k)*parity(ORIGIN[_type(i, j, k)] >> bit)
    return get


def extension(n: int, q: int):
    """Use eighteen directions of the projective line and fill in opposite pairs."""
    if q < 17:
        raise ValueError("the extension requires q >= 17")
    p, f, zeta = physical(n), field(q), word(n, 9)
    h = paley(11)
    size = 2*n

    @lru_cache(maxsize=65536)
    def block(d, x, y, z):
        i, j, k, bit = _split(x, y, z)
        kind = _type(i, j, k)
        s = p(i, j, k)
        if 0 <= d < 6:
            return s*parity(DIRECTIONS[d][kind] >> bit)
        value = s*parity(ORIGIN[kind] >> bit)
        if d == -1:  # origin
            return value
        if d >= 18:  # V, -V, V, -V, ...
            return value*parity(d)
        if bit in (0, 7):
            t = zeta((i+j+k) % n)
            return (1 if t > 0 else -1)*h(abs(t), d-6)
        return value*h(10+bit.bit_count() % 2, d-6)

    @lru_cache(maxsize=4096)
    def direction(a, b, c):
        u, v = f.sub(a, c), f.sub(b, c)
        if u == 0:
            return -1 if v == 0 else 1
        if v == 0:
            return 0
        # The third distinguished direction has slope 1. Number all
        # the remaining slopes using the given numbering of the field.
        return 1 + f.div(v, u)

    def get(i, j, k):
        a, x = divmod(i, size)
        b, y = divmod(j, size)
        c, z = divmod(k, size)
        return block(direction(a, b, c), x, y, z)
    return get
