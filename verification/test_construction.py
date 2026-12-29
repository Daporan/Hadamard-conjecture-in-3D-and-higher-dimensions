"""Tests of the executable construction. No third-party packages are needed."""

import sys
import unittest
from collections import Counter
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from construction import array, check, parameters
from construction.boxes import _four, add
from construction.matrices import (
    _symbol, clifford, conference, field, goethals_seidel, listed, sylvester,
)
from construction.orders import matrix_list, plan
from construction.words import data, golay, recipes, word, yang


class TestExamples(unittest.TestCase):
    def test_examples(self):
        for v in range(2, 34, 2):
            self.assertEqual(check(v), 3*v*(v-1)//2)
        for v, d in [(1, 4), (2, 9), (4, 6), (6, 5), (10, 4)]:
            self.assertEqual(check(v, d), d*v*(v-1)//2)

    def test_invalid_inputs(self):
        for v, d in [(3, 4), (0, 3), (-2, 5), (6, 2), (6.0, 3)]:
            with self.assertRaises(ValueError):
                array(v, d)
        f = array(4)
        with self.assertRaises(TypeError):
            f(0, 1)
        for i in [4, -1, 1.5]:
            with self.assertRaises(IndexError):
                f(1, i, 0)

    def test_plans(self):
        # Exhaust the small finite range in the entrywise implementation.
        counts = Counter()
        for n in range(1, 1_000_000, 2):
            p = plan(n)
            counts[p.method] += 1
            if p.method == "split":
                self.assertEqual(p.n, (3*p.m)**2*p.u + 2*p.h)
                self.assertEqual(p.v*p.L, p.h)
                self.assertLessEqual(12*p.m**2*p.u, p.h**2)
                self.assertLessEqual(p.v, 4*p.u)
                self.assertIn(p.h, matrix_list())
            else:
                f = array(2*n)
                self.assertIn(f(0, n, 2*n-1), (-1, 1))
        self.assertEqual(counts["split"], 499_192)
        self.assertEqual(len(counts), 6)

    def test_transitions(self):
        thresholds = [1_000_000, 3_145_728, 356_160_000]
        thresholds.extend(1 << (37 + 10*j) for j in (0, 1, 4, 10, 25, 50))
        thresholds.append(10**100)
        for edge in thresholds:
            for n in (edge-1, edge+1):
                p, extra = parameters(2*n)
                self.assertEqual(extra, 0)
                self.assertEqual(p.n, (3*p.m)**2*p.u+2*p.h)
                self.assertTrue(p.h % p.L == 0 and p.h**2 >= 12*p.m**2*p.u)
                self.assertLessEqual(p.v, p.u*(4 if n < 3_145_728 else 1))
                cut = 2*(3*p.m)**2*p.u
                f = array(2*n)
                # Reach all eight boxes, both sides of their boundaries,
                # and the last row of the large auxiliary matrix.
                for t in product((0, cut-1, cut, 2*n-1), repeat=3):
                    self.assertIn(f(*t), (-1, 1))

    def test_composed_array(self):
        for r in (3, 9):
            def val(x, y, i, j):
                return _four(r, x, y)[2*i+j]
            support = list(product(range(r), range(r), range(2), range(2)))
            for a, b, c, d in support:
                z = sum(val(x, y, i, j)*val(add(x, a), add(y, b), i ^ c, j ^ d)
                        for x, y, i, j in support)
                self.assertEqual(z, 0 if a or b or c or d else 4*r*r)


class TestWords(unittest.TestCase):
    def perfect(self, n, k, f):
        v = [f(i) for i in range(n)]
        self.assertTrue(all(1 <= abs(t) <= k for t in v))
        for h in range(1, n):
            self.assertEqual(sum((x == y) - (x == -y) for x, y in zip(v, v[h:])), 0)

    def test_golay(self):
        for n in [1, 2, 4, 8, 10, 20, 26, 40, 100, 104, 260, 320, 520]:
            pair = golay(n)
            v = [pair(i) for i in range(n)]
            for h in range(1, n):
                self.assertEqual(sum(a*c+b*d for (a, b), (c, d) in zip(v, v[h:])), 0)

    def test_length_sets(self):
        # Check the precise truncated sets used by the executable constructor.
        for bound, k, shift in [(15_000, 14, 289), (500_000, 19, 10_370)]:
            big = recipes(k, bound-1)
            small = recipes(14, shift)
            bits = sum(1 << x for x in big)
            if k == 19:
                bits |= bits << 1
            cover = 0
            for i in small:
                cover |= bits << i
            mask = (1 << bound)-1
            self.assertEqual(cover & mask, mask)
            for table in (big, small):
                for size, (a, b, c) in table.items():
                    self.assertEqual(size, (2*a+1)*(b+c))

    def test_products(self):
        for i in map(int, data()["base_sequences"]):
            self.perfect(2*i+1, 4, yang(0, i+1, -i-1))
        for a in [1, 3, 5, 10]:
            self.perfect(13*(2*a+1), 4, yang(a, 7, -7))
        for n in [i for i in recipes(16, 50_000, True) if 0 < i < 120]:
            self.perfect(n, 4, word(n, 4))
        for k in (8, 9):
            for n in [1, 2, 3, 7, 17, 47, 97, 157, 241, 397]:
                self.perfect(n, k, word(n, k))


class TestMatrices(unittest.TestCase):
    def orthogonal(self, n, m, diagonal=1):
        a = [[m(i, j) for j in range(n)] for i in range(n)]
        self.assertTrue(all(abs(x) == (diagonal if i == j else 1)
                            for i, row in enumerate(a) for j, x in enumerate(row)))
        for row, col in combinations(a, 2):
            self.assertEqual(sum(x*y for x, y in zip(row, col)), 0)

    def test_finite_fields(self):
        for q in (3, 5, 7, 9, 11, 13, 17, 19, 25, 27, 49, 81, 121, 125):
            f = field(q)
            for x in range(1, q):
                self.assertEqual(f.div(x, x), 1)
                self.assertEqual(len({f.div(y, x) for y in range(q)}), q)
            self.orthogonal(q+1, conference(q), 0)
        self.orthogonal(112, conference(27, 2), 0)

    def test_small(self):
        for n in range(4, 101, 4):
            self.orthogonal(n, listed(n))
        for t in [1, 2, 3, 7, 13, 15, 17, 23]:
            self.orthogonal(4*t, goethals_seidel(t))
        self.orthogonal(96, clifford(96, 4))

    def test_matrices_on_tags(self):
        # Compare the direct bit formula with the actual recursive blocks.
        a = [[1, -1], [-1, -1]]
        b = [[1, 1], [1, -1]]
        for k in range(6):
            n = len(a)
            for i, j in product(range(2*n), repeat=2):
                r, x = divmod(i, n)
                s, y = divmod(j, n)
                for partner in (False, True):
                    t = a[x][y] if r == s else b[x][y]*(1 if r == partner else -1)
                    self.assertEqual(_symbol(k, partner, i, j), t)
                    self.assertEqual(_symbol(k, partner, i+2*n, j+2*n),
                                     sylvester(1, 1)*t)

            def grow(m):
                return [[m[i % n][j % n]*(1 if i < n and j < n else -1)
                         for j in range(2*n)] for i in range(2*n)]
            a, b = grow(b), grow(a)


if __name__ == "__main__":
    unittest.main(verbosity=2)
