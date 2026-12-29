"""Finite fields, conference matrices and the ordinary Hadamard orders used here."""

from __future__ import annotations

from functools import lru_cache
from typing import Callable

from .orders import Plan, factors, matrix_list
from .words import parity, word

Matrix = Callable[[int, int], int]


class Field:
    """Elements of F_q numbered by their coefficients in base p.

    The nonprime case is needed only for small orders. Try the relation
    X^d = r until the powers of X visit every nonzero vector exactly once.
    Then every nonzero element of the quotient ring is a unit.
    """

    def __init__(self, q):
        fac = factors(q)
        if len(fac) != 1 or q % 2 == 0:
            raise ValueError(f"{q} is not an odd prime power")
        self.q, self.p = q, fac[0][0]
        if q == self.p:
            return

        p = self.p
        for r in range(1, q):
            if r % p == 0:
                continue
            powers, logs, v = [], [-1]*q, 1
            while v and logs[v] == -1:
                logs[v] = len(powers)
                powers.append(v)
                lead, u = divmod(v*p, q)
                v = self._combine(u, r, lead)
            if v == 1 and len(powers) == q-1:
                self.exp, self.log = powers, logs
                return
        raise ArithmeticError(f"no primitive polynomial found for {q}")

    def _combine(self, x, y, b):
        """Add b*y to x, digit by digit."""
        result, unit, p = 0, 1, self.p
        while x or y:
            result += unit * ((x+b*y) % p)
            x, y, unit = x//p, y//p, unit*p
        return result

    def sub(self, x, y):
        return (x-y) % self.p if self.q == self.p else self._combine(x, y, -1)

    def div(self, x, y):
        if not y:
            raise ZeroDivisionError
        if not x:
            return 0
        if self.q == self.p:
            return x*pow(y, -1, self.p) % self.p
        return self.exp[(self.log[x]-self.log[y]) % (self.q-1)]

    def character(self, x):
        if not x:
            return 0
        if self.q == self.p:
            return 1 if pow(x, self.p//2, self.p) == 1 else -1
        return parity(self.log[x])


@lru_cache(maxsize=64)
def field(q: int) -> Field:
    return Field(q)


@lru_cache(maxsize=64)
def conference(q: int, doublings: int = 0) -> Matrix:
    """Paley conference matrix of order q+1, with infinity first."""
    if doublings:
        if q % 4 != 3 or doublings < 0:
            raise ValueError("doubling requires a skew conference matrix")
        smaller = conference(q, doublings-1)
        size = (q+1) << (doublings-1)

        def larger(i, j):
            a, x = divmod(i, size)
            b, y = divmod(j, size)
            if a == b:
                return parity(a)*smaller(x, y)
            return smaller(x, y) + parity(a)*(x == y)
        return larger

    f = field(q)

    def get(i, j):
        if i == j:
            return 0
        if i == 0:
            return 1
        if j == 0:
            return parity(q//2)
        return f.character(f.sub(i-1, j-1))
    return get


def paley(q: int) -> Matrix:
    c = conference(q)
    if q % 4 == 3:
        return lambda i, j: c(i, j) + (i == j)

    def get(i, j):
        a, x = divmod(i, q+1)
        b, y = divmod(j, q+1)
        return parity(a*b) * (c(x, y) + parity(a+b)*(x == y))
    return get


def sylvester(i: int, j: int) -> int:
    return parity((i & j).bit_count())


def amplify(base: Matrix, size: int, extra: int) -> Matrix:
    if extra == 0:
        return base

    def get(i, j):
        a, x = divmod(i, size)
        b, y = divmod(j, size)
        return sylvester(a, b)*base(x, y)
    return get


def goethals_seidel(t: int) -> Matrix:
    """Order 4*t from a word on four signed basis directions."""
    w = word(t, 4)
    indices = ((1, 2, 3, 4), (-2, 1, -4, 3), (-3, 4, 1, -2), (-4, -3, 2, 1))

    def get(i, j):
        a, x = divmod(i, t)
        b, y = divmod(j, t)
        block = indices[a][b]
        if a == b:
            k = x-y
        elif a == 0 or b == 0:
            k = x+y
        else:
            k = -x-y
        letter = w(k % t)
        sign = 1 if block*letter > 0 else -1
        return -sign if abs(block) == abs(letter) else sign
    return get


@lru_cache(maxsize=64)
def listed(h: int) -> Matrix:
    q, e = matrix_list()[h]
    size = h >> e
    base = paley(q) if q else goethals_seidel(size//4)
    return amplify(base, size, e)


def _symbol(color: int, partner: bool, i: int, j: int) -> int:
    """Closed form of the doubling recursion for a noncentral symbol.

    At step color+1 the new upper-right block is B and the diagonal
    blocks are A. Above this level the extra factors are Sylvester signs.
    Below it the auxiliary factors are K, except possibly the last one.
    """
    level = color + 1
    s = sylvester(i >> (level+1), j >> (level+1))
    a, b = (i >> level) & 1, (j >> level) & 1
    use_b = a != b
    if use_b and a != partner:
        s = -s
    lower = ((1 << level)-1) ^ 1
    s *= parity(((i | j) & lower).bit_count())
    use_h = use_b ^ bool(color % 2)
    return s * parity((i & j if use_h else i | j) & 1)


def clifford(h: int, directions: int) -> Matrix:
    """Order h = 2^e (2a+1) from a word of length a on at most e-1 directions."""
    size = h & -h
    odd = h//size
    if size < 1 << (directions+1):
        raise ValueError("insufficient powers of two")
    w = word(odd//2, directions)

    def get(i, j):
        a, x = divmod(i, size)
        b, y = divmod(j, size)
        k = (a-b) % odd
        if k == 0:
            return sylvester(x, y)
        partner = k > odd//2
        t = w((odd-k if partner else k)-1)
        return (1 if t > 0 else -1) * _symbol(abs(t)-1, partner, x, y)
    return get


def matrix(plan: Plan) -> Matrix:
    if plan.colors:
        return clifford(plan.h, plan.colors)
    size = plan.h >> plan.dyadic
    return amplify(listed(size), size, plan.dyadic)
