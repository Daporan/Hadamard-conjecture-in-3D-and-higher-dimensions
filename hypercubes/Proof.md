# A direct construction in dimension four

[Six-page paper](HadamardHypercubes.pdf) · [Lean proof](lean/Hyperplanes.lean) · [Statement in coordinates](lean/Check.lean) · [Examples](hyperplanes.py)

**Theorem.** For $d\ge 4$ and $v>1$, an array of signs of side $v$ and dimension $d$ with pairwise orthogonal parallel coordinate hyperplanes exists exactly when $v$ is even.

The necessity follows immediately. A sum of $v^{d-1}$ signs cannot vanish if $v$ is odd. At $v=1$ the condition is vacuous. To raise the dimension, replace the first argument of an array by the sum of two arguments modulo $v$. When comparing two values of either summand, fix the other one and use orthogonality in the original array. On each other axis every summand of the old inner product now occurs $v$ times. This is the operation in [Krčadinac, Pavčević and Tabak, Theorem 1.2](https://arxiv.org/abs/2305.12415).

It suffices to construct the four-dimensional array. The reason for working in dimension four is that we can treat the coordinates in pairs. Each pair selects a word to use on the other pair.

## 1. Two pairs of coordinates

Let $v=2n$, $X=\mathbb Z/n\mathbb Z$ and $`B=\{0,1\}`$. Identify the coordinates with $X\times B$. Write $`\mathcal A=\{\pm e_{rs}:r,s\in B\}`$ for the signed standard basis vectors in four dimensions. For $u=\varepsilon e_{rs}$ set

```math
M_u(a,b)=\varepsilon(-1)^{ab+ra+sb}.
```

Every $M_u$ has orthogonal rows and orthogonal columns, and

```math
\sum_{a,b\in B} M_u(a,b)M_w(a,b)=4\langle u,w\rangle .
```

Indeed the two occurrences of $ab$ cancel and the two binary sums separate.

Partition $X^2$ into $R$ nonempty groups, indexed by $I$, and write $g(p)$ for the group of $p$. Each group must be a **matching**. Two different points in it have distinct first coordinates and distinct second coordinates. Choose functions $C_t:X^2\to\mathcal A$ for $t\in I$ such that

```math
\begin{gathered}
\sum_{q\in g^{-1}(h)}\langle C_t(q),C_{t'}(q)\rangle=0\\[2pt]
(h\in I,\ t\ne t').
\end{gathered}
```

Thus on a group of size $m$ we need $R$ orthogonal words of length $m$. The choices for different groups are independent.

For $P=((i,a),(j,b))$, put $p=(i,j)$ and $F_t(P)=M_{C_t(p)}(a,b)$. Use $Q,q$ for the second pair. Define

```math
H(P,Q)=F_{g(q)}(P)\,F_{g(p)}(Q).
```

To compare two values of the first coordinate, use $P'=((i',a'),(j,b))$. Summing first over the two free bits of $Q$ gives

```math
\begin{aligned}
&\sum_Q H(P,Q)H(P',Q)\\[2pt]
&\quad=4\sum_{h\in I}F_h(P)F_h(P')\\[2pt]
&\qquad\cdot\sum_{q\in g^{-1}(h)}\langle C_{g(p)}(q),C_{g(p')}(q)\rangle .
\end{aligned}
```

If $i\ne i'$, the matching condition gives $g(p)\ne g(p')$ and each inner sum vanishes. If $i=i'$ and $a\ne a'$, each inner sum equals the size of its group and summing over $b$ gives zero by row orthogonality. For the second coordinate use the matching property with $i$ fixed and column orthogonality. The symmetry $H(P,Q)=H(Q,P)$ handles the other two coordinates.

## 2. Words of two consecutive lengths

A binary complementary pair $A,B'$ of length $t$ has

```math
\begin{gathered}
\sum_{i=0}^{t-1-k}(A_i A_{i+k}+B'_i B'_{i+k})=0\\[2pt]
(1\le k < t).
\end{gathered}
```

We use lengths $2^j s$ for $j\ge0$ and $`s\in\{1,10,26\}`$. The starting signs are encoded by integers, with a set bit at position $i$ indicating a minus sign at index $i$, starting at zero.

| $s$ | $A$ | $B'$ |
|---:|---:|---:|
| 1 | 0 | 0 |
| 10 | 172 | 772 |
| 26 | 2534680 | 60622224 |

Direct substitution checks all 34 positive lags. Doubling replaces the pair by $(A\Vert B',A\Vert(-B'))$. Products crossing the join cancel and the others give twice the old sum.

**Lemma.** For $m=2t$ or $2t+1$ there are $2m$ mutually orthogonal words of length $m$ over $\mathcal A$.

On $\mathbb Z/m\mathbb Z$ let $a$ be $A$ on positions $0,\ldots,t-1$ and $b$ be $B'$ on positions $t,\ldots,2t-1$. Extend both by zero. Let $c$ be the indicator of the extra position if present, and zero otherwise. Form

```math
\begin{gathered}
U(x)=(a(x),b(x),c(x),0),\\[2pt]
V(x)=(b(-x),-a(-x),0,c(-x)).
\end{gathered}
```

Each has one sign at each position. The $m$ translates of $U$ are orthogonal because the cyclic inner product at a nonzero shift is the sum of the aperiodic products in that residue class. Each vanishes by complementarity and the single impulse contributes zero. Reflection and a signed coordinate permutation give the same conclusion for $V$. Between the families the product is

```math
\begin{aligned}
&\sum_x\bigl(a(x-i)b(j-x)\\[2pt]
&\quad-b(x-i)a(j-x)\bigr)=0
\end{aligned}
```

by $x\mapsto i+j-x$. This proves the lemma.

## 3. Cutting the grid into matchings

Suppose $L=2t$ comes from a complementary pair and

```math
L\le n,\qquad \lfloor n^2/L\rfloor\le 2L .
```

If $n=L$ or $L+1$, use $g(i,j)=i+j$ modulo $n$. There are $n$ groups of size $n$ and the lemma supplies $2n$ words on each.

For $n\ge L+2$, write $n^2=RL+p$, $0\le p<L$. Then $n\le R\le 2L$ and $p<R$. Visit the points in the order

```math
\begin{gathered}
u\longmapsto (u\bmod n,\ (u+\lfloor u/n\rfloor)\bmod n),\\[2pt]
0\le u < n^2 .
\end{gathered}
```

The first coordinate and the difference recover the remainder and quotient of $u$ by $n$. Cut this list into $p$ groups of size $L+1$ followed by $R-p$ groups of size $L$.

![First two matchings of the eleven by eleven grid. The second crosses a diagonal boundary.](matchings.png)

Within one group two ordered positions differ by $1\le\delta\le L\le n-2$. Their first coordinates differ by $\delta$ modulo $n$. Their second coordinates differ by $\delta$ or $\delta+1$, since the quotient increases by at most one. Neither difference vanishes. These groups are matchings, and the lemma supplies at least $R$ words on each.

For $n\ge32$ choose the power of two $r$ with $32r\le n<64r$. Use $L=32r,40r,52r$ on the intervals with endpoints $32r,40r,52r,64r$ respectively, including each left endpoint. The half-lengths are available by doubling and $n/L<\sqrt 2$ in each interval.

## 4. Small half-orders

The same argument covers the following intervals.

| $n$ | 2–3 | 4–5 | 8–11 | 16–22 | 23–28 |
|---|---:|---:|---:|---:|---:|
| $L$ | 2 | 4 | 8 | 16 | 20 |
| Maximum of $\lfloor n^2/L\rfloor$ | 4 | 6 | 15 | 30 | 39 |

For the ten remaining values use $g(i,j)=i+j$ and $C_t(i,j)=D(i+t)$ modulo $n$. On each group the first coordinate runs through all $n$ values. Thus it suffices to check that the translates of a single word $D$ are orthogonal. Lowercase `a,b,c,d` denote $e_{00},e_{01},e_{10},e_{11}$, respectively. Uppercase gives the negatives.

| $n$ | $D$ |
|---:|---|
| 1 | `a` |
| 6 | `AaacDc` |
| 7 | `bBBacdc` |
| 12 | `bBABaadDcdcc` |
| 13 | `bAaBaaacdDDdc` |
| 14 | `AaAaaaacdCDcdc` |
| 15 | `bABaabaacCDdDcc` |
| 29 | `BabaAbABabaaBaaCCcDCDdDdCDccc` |
| 30 | `bBBBBAbBAAaBABaDcCdCCDCccdDdcc` |
| 31 | `BbbaAaAAaaaaabBaCcDcdDDDdddcdCc` |

The following check on each string gives zero at all 148 nonzero shifts.

```python
for k in range(1, len(D)):
    E = D[k:] + D[:k]
    assert sum((x == y) - (x == y.swapcase()) for x, y in zip(D, E)) == 0
```

This supplies the last matchings and proves the theorem. [Lean checks](lean/Hyperplanes.lean) the words using their binary encodings. The [four-dimensional proof](lean/Check.lean) is independent of the [cube construction](../cubes/Proof.md).
