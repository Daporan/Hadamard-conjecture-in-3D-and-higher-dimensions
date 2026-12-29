"""Entrywise construction of a (v,d,d-1)-Hadamard hypercube.

Use H = Hypercube(v,d), then H(x_1,...,x_d) with zero-based coordinates.
Uses only the Python standard library. The optional dense verification in the
test program uses NumPy. Public functions use integer arithmetic throughout.
"""
from argparse import ArgumentParser

# Three nonnegative bit masks code the two color bits and the sign bit.
CYCLIC = {
    1: (0, 0, 0),
    6: (56, 16, 17),
    7: (112, 39, 6),
    12: (4032, 715, 142),
    13: (8064, 3849, 1546),
    14: (16256, 5376, 1541),
    15: (32512, 7205, 5638),
    29: (536838144, 49549989, 56463569),
    30: (1073709056, 237283551, 75152318),
    31: (2147418112, 401891335, 551895249),
}
GOLAY = {1: (0, 0), 10: (172, 772), 26: (2534680, 60622224)}


def bit(x, i):
    return (x >> i) & 1


def pair_symbol(t, row, i):
    """Letter i of row 0 or 1 of a complementary pair of length t."""
    sign = 1
    while t not in GOLAY:
        if t % 2 or t < 2:
            raise ValueError("unsupported complementary length")
        t //= 2
        if i >= t:
            i -= t
            if row:
                sign = -sign
            row = 1
        else:
            row = 0
    return sign * (1 - 2*bit(GOLAY[t][row], i))


def letter(L, m, row, index):
    """Return (color bit 1, color bit 2, sign) for an orthogonal word."""
    if L == 0:
        p, q, r = CYCLIC[m]
        i = (index + row) % m
        return bit(p, i), bit(q, i), 1 - 2*bit(r, i)
    reflected = row >= m
    i = (row - index if reflected else index - row) % m
    if i == L:
        return 1, int(reflected), 1
    band, offset = divmod(i, L // 2)
    s = pair_symbol(L // 2, band, offset)
    if reflected:
        return 0, 1 - band, s if band else -s
    return 0, band, s


def length(n):
    if n in CYCLIC:
        return 0
    if n < 32:
        return next(L for L in (2, 4, 8, 16, 20)
                    if L <= n and n*n // L <= 2*L)
    r = 1 << (n.bit_length() - 6)
    return 32*r if n < 40*r else 40*r if n < 52*r else 52*r


class Hypercube:
    def __init__(self, v, d=4):
        if not isinstance(v, int) or v <= 0 or v % 2:
            raise ValueError("side v must be a positive even integer")
        if not isinstance(d, int) or d < 4:
            raise ValueError("dimension d must be an integer at least 4")
        self.v, self.d = v, d
        self.n = n = v // 2
        self.L = L = length(n)
        self.latin = L == 0 or n <= L + 1
        self.r, self.p = (n, 0) if self.latin else divmod(n*n, L)

    def locate(self, i, j):
        """Return group, size of group, and position inside group."""
        n, L, p = self.n, self.L, self.p
        if self.latin:
            return (i+j) % n, n, i
        u = n*((j-i) % n) + i
        start = p*(L+1)
        if u < start:
            g, z = divmod(u, L+1)
            return g, L+1, z
        g, z = divmod(u-start, L)
        return p+g, L, z

    def face(self, x, y, other_group):
        _, m, z = self.locate(x//2, y//2)
        c, e, s = letter(self.L, m, other_group, z)
        a, b = x % 2, y % 2
        return -s if (a*b + a*c + b*e) % 2 else s

    def __call__(self, *coord):
        if len(coord) != self.d:
            raise ValueError(f"expected {self.d} coordinates")
        if not all(isinstance(a, int) and 0 <= a < self.v for a in coord):
            raise ValueError(f"expected integer coordinates in [0,{self.v})")
        x = sum(coord[:-3]) % self.v
        y, z, w = coord[-3:]
        g = self.locate(x//2, y//2)[0]
        h = self.locate(z//2, w//2)[0]
        return self.face(x, y, h) * self.face(z, w, g)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int, help="even side length")
    parser.add_argument("coordinates", type=int, nargs="+", help="four or more coordinates")
    args = parser.parse_args()
    print(Hypercube(args.v, len(args.coordinates))(*args.coordinates))
