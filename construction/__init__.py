"""Sign arrays with orthogonal parallel coordinate hyperplanes."""

from __future__ import annotations

from itertools import combinations, product
from math import comb

from .boxes import split_cube, translations, triangle
from .fields import extension, symmetric, table
from .orders import Plan, plan
from .words import parity

__all__ = ["array", "check", "parameters"]


def parameters(side: int) -> tuple[Plan, int]:
    """Plan for the reduced half-order and number of final doublings."""
    if not isinstance(side, int) or side < 2 or side % 2:
        raise ValueError("the side must be a positive even integer")
    extra = (side & -side).bit_length()-2
    return plan(side >> (extra+1)), extra


def _base(p):
    if p.method == "unit":
        return triangle
    if p.method == "split":
        return split_cube(p)
    if p.method == "translation":
        return translations(p.n)
    if p.method == "projective":
        return extension(p.p, p.q)
    if p.method == "symmetric":
        return symmetric(p.q)
    if p.method == "table":
        return table(p.p)
    raise ArithmeticError("unknown construction")


def array(side: int, dimension: int = 3):
    """Return a function of dimension indices, each in range(side).

    There is no allocation proportional to the volume. The case side=1
    is included as a vacuous example.
    """
    if not isinstance(dimension, int) or dimension < 3:
        raise ValueError("dimension must be an integer >= 3")
    if side == 1 and isinstance(side, int):
        base, extra = lambda i, j, k: 1, 0
    else:
        p, extra = parameters(side)
        base = _base(p)
    low = (1 << extra)-1

    def get(*coords):
        if len(coords) != dimension:
            raise TypeError(f"expected {dimension} coordinates")
        for t in coords:
            if not isinstance(t, int) or not 0 <= t < side:
                raise IndexError(f"invalid coordinate {t} for side {side}")
        i, j = coords[:2]
        k = coords[2] if dimension == 3 else sum(coords[2:]) % side
        if not extra:
            return base(i, j, k)
        mask = ((i & j) ^ (j & k) ^ (k & i)) & low
        return parity(mask.bit_count())*base(i >> extra, j >> extra, k >> extra)
    return get


def check(side: int, dimension: int = 3) -> int:
    """Exhaustively check a small example and return the comparison count.

    This routine visits the entire array. Use array() directly for large
    inputs. Each plane is packed into a bit vector as it is enumerated.
    """
    get = array(side, dimension)
    area = side**(dimension-1)
    for axis in range(dimension):
        planes = []
        for pos in range(side):
            buf = bytearray((area+7)//8)
            for k, free in enumerate(product(range(side), repeat=dimension-1)):
                x = get(*free[:axis], pos, *free[axis:])
                if x not in (-1, 1):
                    raise ArithmeticError(f"non-sign entry {x}")
                if x < 0:
                    buf[k//8] |= 1 << (k % 8)
            planes.append(int.from_bytes(buf, "little"))
        for a, b in combinations(range(side), 2):
            distance = (planes[a] ^ planes[b]).bit_count()
            if 2*distance != area:
                raise ArithmeticError(f"axis {axis}, positions {a}, {b}, distance {distance}")
    return dimension*comb(side, 2)
