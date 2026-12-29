"""Independent finite checks for the example generator (requires NumPy).
Run python3 test_hyperplanes.py without Python's -O option."""
import itertools
from functools import lru_cache

import numpy as np
from hyperplanes import Hypercube, CYCLIC, GOLAY, letter, pair_symbol


@lru_cache(maxsize=None)
def stock(L, m):
    r = 2*m if L else m
    A = np.zeros((r, m, 4), dtype=np.int32)
    for i in range(r):
        for j in range(m):
            a, b, s = letter(L, m, i, j)
            assert abs(s) == 1
            A[i,j,2*a+b] = s
    T = A.reshape(r,-1)
    assert np.array_equal(T @ T.T, m*np.eye(r,dtype=np.int32))
    return A


def check_inputs(n):
    H = Hypercube(2*n)
    loc = [[H.locate(i,j) for j in range(n)] for i in range(n)]
    seen = [set() for _ in range(H.r)]
    sizes = [None]*H.r
    for i, row in enumerate(loc):
        assert len({g for g,m,z in row}) == n
        assert len({loc[j][i][0] for j in range(n)}) == n
        for g, m, z in row:
            assert 0 <= g < H.r and 0 <= z < m and sizes[g] in (None,m)
            sizes[g] = m
            seen[g].add(z)
    assert [len(s) for s in seen] == sizes
    assert sum(sizes) == n*n
    for m in set(sizes):
        assert stock(H.L,m).shape[0] >= H.r


def check_dense(v,d):
    H = Hypercube(v,d)
    B = np.fromiter((H(*p) for p in itertools.product(range(v),repeat=d)),
                    np.int64, count=v**d).reshape((v,)*d)
    assert np.all(abs(B)==1)
    for i in range(d):
        M = np.moveaxis(B,i,0).reshape(v,-1)
        assert np.array_equal(M @ M.T, (v**(d-1))*np.eye(v,dtype=np.int64))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so assertions are active")
    for t in GOLAY:
        a, b = [[pair_symbol(t,i,k) for k in range(t)] for i in range(2)]
        for h in range(1,t):
            assert sum(a[k]*a[k+h]+b[k]*b[k+h] for k in range(t-h)) == 0
    for n in range(1,129):
        check_inputs(n)
    print("All word inner products and graph partitions at half-orders 1 to 128 passed.")
    for v in range(2, 22, 2):
        check_dense(v,4)
    for v,d in [(2,8),(4,6),(6,5),(10,5)]:
        check_dense(v,d)
    print("Direct integral Gram tests passed for sides 2,4,...,20 in dimension 4")
    print("and (side, dimension) = (2,8), (4,6), (6,5), (10,5).")
    for n in [2**k+a for k in (8,32,64,138) for a in (-1,0,1)]:
        H = Hypercube(2*n)
        assert abs(H(0,n+1,2*n-1,n-1)) == 1
    print("Large-order random access passed.")
