"""Choose exact parameters without searching for a sign tensor."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from math import isqrt

from .words import data, recipes

# n + 1 = 2^k (q + 1), with q a prime power congruent to 3 mod 4.
SKEW = {15: (7, 1), 39: (19, 1), 55: (27, 1), 111: (27, 2),
        119: (59, 1), 143: (71, 1), 455: (227, 1), 767: (383, 1)}


@dataclass(frozen=True)
class Plan:
    """One of the constructions for an odd half-order n."""

    n: int
    method: str
    p: int = 0       # starting table size
    q: int = 0       # field order
    m: int = 0       # ternary parameter
    L: int = 0       # small matrix order
    u: int = 0       # word length
    h: int = 0       # large matrix order
    dyadic: int = 0  # extra doublings for a matrix obtained from the finite list
    colors: int = 0  # directions for a matrix obtained from a word

    @property
    def v(self) -> int:
        return self.h // self.L

    def describe(self) -> str:
        if self.method == "split":
            return (f"{self.n} = {(3*self.m)**2} × {self.u} + 2 × {self.h}, "
                    f"m = {self.m}, L = {self.L}, v = {self.v}")
        if self.method == "projective":
            return f"projective extension of a size-{self.p} table over F_{self.q}"
        if self.method == "table":
            return f"balanced table of size {self.p}"
        if self.method == "symmetric":
            return f"symmetric conference matrix over F_{self.q}"
        if self.method == "translation":
            return f"nine translated cubes with a word of length {self.n//9}"
        return "side-two cube"


def factors(n: int) -> list[tuple[int, int]]:
    """Only invoked for bounded auxiliary orders."""
    out, p = [], 2
    while p*p <= n:
        if n % p == 0:
            power = 1
            while n % p == 0:
                n //= p
                power *= p
            out.append((p, power))
        p += 1 if p == 2 else 2
    if n > 1:
        out.append((n, n))
    return out


@cache
def matrix_list() -> dict[int, tuple[int, int]]:
    """Order -> (Paley field, extra doublings), with 0 for a four-word order."""
    out = {}
    sieve = bytearray(b"\1")*200_001
    for p in range(2, 448):
        if sieve[p]:
            sieve[p*p::p] = b"\0"*((200_000-p*p)//p+1)
    for p in range(3, 200_000, 2):
        if not sieve[p]:
            continue
        extra = 1 if p % 4 == 1 else 0
        for j in range(extra, 5):
            h = (p+1) << j
            if h <= 200_000:
                out[h] = (p, j-extra)
    for t in recipes(16, 50_000, True):
        for j in range(4):
            h = (4*t) << j
            if 0 < h <= 200_000:
                out.setdefault(h, (0, j))
    return out


def _by_table(n: int) -> Plan:
    if n == 1:
        return Plan(n, "unit")
    if n % 9 == 0:
        return Plan(n, "translation")
    f = factors(n)
    if len(f) == 1:
        return Plan(n, "table", p=n)
    if len(factors(2*n-1)) == 1:
        return Plan(n, "symmetric", q=2*n-1)
    stock = sorted(set(SKEW) | set(map(int, data()["cyclic_rows"])))
    if n in stock:
        return Plan(n, "table", p=n)
    if len(f) == 2:
        p, q = sorted(t for _, t in f)
        if q >= 17:
            return Plan(n, "projective", p=p, q=q)
    for p in stock:
        if n % p == 0 and n//p >= 17 and len(factors(n//p)) == 1:
            return Plan(n, "projective", p=p, q=n//p)
    raise ArithmeticError(f"uncovered half-order {n}")


def _small(n: int) -> Plan:
    # n = g*u + 2*L*v. For each of the two L, u lies in one residue
    # class modulo 2*L and v <= 4*u. Restrict the loop to that interval.
    for m, L in [(3, 4), (9, 16)]:
        g = (3*m)**2
        low = 1 + (n-1)//(g + 8*L)
        offset = (n*pow(g, -1, 2*L) - low) % (2*L)
        for u in range(low+offset, (n-1)//g+1, 2*L):
            if m == 3 and u not in recipes(16, 50_000, True):
                continue
            h = (n - g*u)//2
            if 12*m*m*u <= h*h and h in matrix_list():
                return Plan(n, "split", m=m, L=L, u=u, h=h)
    return _by_table(n)


@cache
def _grid9():
    reps = {}
    for v in range(240, 4097):
        if 16*v in matrix_list():
            reps.setdefault((16*v) % 729, 16*v)
    if len(reps) != 729:
        raise ArithmeticError("incomplete residue grid")
    return reps


def _large(n: int) -> Plan:
    if n < 356_160_000:
        m, L, b, high = 9, 16, 46, 65_536
    elif n < (1 << 37):
        m, L, b, high = 27, 64, 103, 3_392_000
    else:
        j = (n.bit_length() - 38)//10
        m = 3**(j+3)
        L, b, e = 1 << m.bit_length(), 9*m, 4*j+10
        high = 4*((3*m)**2 << e)
    g = (3*m)**2
    lift = max(0, (n // ((b+2)*high)).bit_length() - 1)
    wanted = n * pow(2, -lift-1, g) % g
    dyadic = colors = 0
    if n < 356_160_000:
        h0 = _grid9()[wanted]
        dyadic = lift
    elif n < (1 << 37):
        h0 = 512*(63 + (wanted * pow(512, -1, g) - 63) % g)
        colors = 8
    else:
        a = g + ((wanted * pow(2, -e, g) - 1) * pow(2, -1, g)) % g
        h0 = (2*a+1) << e
        colors = e-1
    h = h0 << lift
    u, rest = divmod(n-2*h, g)
    if (rest or u <= 0 or h % L or h*h < 12*m*m*u
            or h//L > (4 if n < 3_145_728 else 1)*u):
        raise ArithmeticError("invalid interval parameters")
    return Plan(n, "split", m=m, L=L, u=u, h=h, dyadic=dyadic, colors=colors)


def plan(n: int) -> Plan:
    """Return parameters for side 2*n, where n is positive and odd."""
    if n < 1 or n % 2 == 0:
        raise ValueError("the reduced half-order must be positive and odd")
    return _small(n) if n < 1_000_000 else _large(n)
