"""Translation families and the eight boxes of the additive construction.

An element of F_3^k is a nonnegative integer with k ternary digits.
The two binary coordinates of an offset are packed into a two-bit integer.
"""

from __future__ import annotations

from functools import lru_cache

from .matrices import matrix, sylvester
from .orders import Plan
from .words import parity, word


@lru_cache(maxsize=4096)
def add(x: int, y: int) -> int:
    result, unit = 0, 1
    while x or y:
        result += unit*((x+y) % 3)
        x, y, unit = x//3, y//3, 3*unit
    return result


@lru_cache(maxsize=4096)
def neg(x):
    result, unit = 0, 1
    while x:
        result += unit*((-x) % 3)
        x, unit = x//3, 3*unit
    return result


def _seed(x, y):
    return (parity(x == 0), parity(y == 0),
            parity(x == y), -parity((x+y) % 3 == 0))


@lru_cache(maxsize=4096)
def _four(r, x, y):
    """Four values of the perfect array at fixed ternary coordinates."""
    a = _seed(x % 3, y % 3)
    r, x, y = r//3, x//3, y//3
    while r > 1:
        b = _seed(x % 3, y % 3)
        s, t = int(a[0] != a[1]), int(a[2] != a[3])
        a = (a[0]*b[s], a[0]*b[2+s], a[2]*b[t], a[2]*b[2+t])
        r, x, y = r//3, x//3, y//3
    return a


def _root(r, length, letters):
    @lru_cache(maxsize=2048)
    def split(t):
        outer, z = divmod(t, 2*r)
        return outer, z//2, z % 2

    def get(i, j, k):
        a, x, b = split(i)
        c, y, d = split(j)
        e, z, f = split(k)
        letter = letters((a+c+e) % length)
        tag = abs(letter)-1
        left = add(add(tag, x), z)
        right = add(add(neg(tag), y), z)
        return (1 if letter > 0 else -1)*_four(r, left, right)[2*(b ^ f)+(d ^ f)]
    return get


def translations(n: int):
    # Nine compatible cubes of side 18, one for each letter.
    return _root(9, n//9, word(n//9, 9))


def quaternion(a: int, x: int) -> int:
    """Sign of the quaternion product. The output index is a xor x."""
    return parity((a & x).bit_count() + (a >> 1)*(x & 1))


def triangle(i, j, k):
    return parity(i*j+j*k+k*i)


def _offsets(m, color, row, q):
    if m == 3:
        # The four trits occur in the order (low, high) of each argument.
        x, y = ((0, 0), (3, 0), (0, 1), (0, 3))[color]
        a, b = ((0, 0), (3, 5), (6, 6), (3, 1))[row]
        return add(x, a)+q, add(add(y, b), 2*q)
    return 3*color+q, add(row, 2*q)


def split_cube(plan: Plan):
    """Construct a cube of side 2*(r*r*u+2*h)."""
    m, u, h = plan.m, plan.u, plan.h
    r, L, w = 3*m, plan.L, h//4
    cut = 2*r*r*u
    root = _root(r, r*u, word(r*u, r))
    colors = 4 if m == 3 else 8 if plan.v > u else m
    letters, big = word(u, colors), matrix(plan)

    @lru_cache(maxsize=2048)
    def small(t):
        # The first bit q is the same in all four uses of an S label.
        q, t = divmod(t-cut, 2*h)
        a, p = divmod(t, h)
        return q, a, p

    @lru_cache(maxsize=4096)
    def post(d, i):
        z, b = divmod(i, 2)
        outer, x = divmod(z, r)
        a, y = divmod(outer, r)
        return (a, add(y, x if d != 1 else 0), add(neg(y), x if d != 0 else 0),
                (2, 1, 3)[d]*b)

    def srr(d, s, i, j):
        e, f = (d+1) % 3, (d+2) % 3
        q, c, p = small(s)
        t, row = divmod(p, L)
        a, x1, y1, b1 = post(e, i)
        b, x2, y2, b2 = post(f, j)
        spin, t = divmod(t, u)
        address = (t + parity(spin)*a + parity(spin//2)*b) % u
        letter = letters(address)
        color = abs(letter)-1
        sign = (1 if letter > 0 else -1)*quaternion(spin, color % 4)
        color ^= spin
        x, y = _offsets(m, color, row, q)
        bits = b1 ^ b2 ^ ((2, 1, 3)[d]*c) ^ (2, 1, 3)[e]
        left, right = add(add(x1, x2), x), add(add(y1, y2), y)
        return sign*sylvester(color, row)*_four(r, left, right)[bits]

    def rss(i, s, t):
        z, b = divmod(i, 2)
        outer, x = divmod(z, r)
        a, digit = divmod(outer, 3)
        slot = a*r+x
        row, shift = divmod(slot, w)
        q, c, p = small(s)
        qq, cc, pp = small(t)
        spin = (parity(b)*(digit+q+qq)) % 3
        tag, offset = divmod(p, w)
        moved = (tag ^ spin)*w
        sign = parity(q+qq+c+b*c+(c+b)*cc)*quaternion(spin, tag)
        return sign * big(row, moved+offset) * big(moved+(offset+shift) % w, pp)

    def sss(i, j, k):
        a, b, x = small(i)
        c, d, y = small(j)
        e, f, z = small(k)
        return triangle(a, c, e)*triangle(b, d, f)*big(y, z)*big(x, y)*big(x, z)

    def get(i, j, k):
        if i < cut:
            if j < cut:
                return root(i, j, k) if k < cut else srr(2, k, i, j)
            return srr(1, j, k, i) if k < cut else rss(i, j, k)
        if j < cut:
            return srr(0, i, j, k) if k < cut else rss(j, k, i)
        return rss(k, i, j) if k < cut else sss(i, j, k)
    return get
