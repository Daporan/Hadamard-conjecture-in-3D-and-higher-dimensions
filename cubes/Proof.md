# Hadamard cubes of every even order

[PDF](paper/HadamardCubes.pdf) · [Lean guide](Formalization.md) · [Verification](lean/README.md) · [Examples](../construction/README.md)

**Abstract.** We construct a sign cube of every positive even side whose parallel coordinate planes are pairwise orthogonal in each direction. The main construction joins two parts on every axis. Translations of a perfect binary array on one part and signed quaternion actions on the other part enforce opposite shift identities. The resulting formula covers every even side from two million onward. A finite covering argument using complementary sequences, conference matrices and the directions of an affine plane completes the proof. The classification extends to every dimension at least three. The proofs, including the finite checks, are formalized in Lean 4.

## 1. Statement and reductions

Let $`[s]=\{0,\ldots,s-1\}`$. For an array $`H:[s]^d\to\{-1,1\}`$ write $H_{i,a}(x)$ for the entry obtained by inserting $a$ at position $i$ into the tuple $x$ of free coordinates. We require

```math
\begin{gathered}
\sum_{x\in[s]^{d-1}} H_{i,a}(x)H_{i,b}(x)=0\\[2pt]
(i\in[d],\ a,b\in[s],\ a\ne b).
\end{gathered}
\quad (1)
```

**Theorem.** For integers $d\ge3$ and $s>1$, an array satisfying (1) exists if and only if $s$ is even.

This is the $(s,d,d-1)$ condition of Bahmanian and Suda [1]. At $d=3$ each comparison uses two whole square planes. Exactly half their entries agree. No line condition is imposed. The general question is described in [2,3]. Recent examples include the cube of side 22 in [11]. The ordinary matrix conjecture is a separate problem.

Necessity follows because a sum of $s^{d-1}$ signs must be even to vanish. At $s=1$ the condition is vacuous. To raise the dimension, replace the last argument by the sum of two arguments modulo $s$ [3, Theorem 1.2]. A comparison on either new axis is zero for each fixed value of the other summand. On any old axis each term of the original comparison occurs $s$ times.

Write $C(s)$ for existence in dimension three. Tensoring two cubes, pairing corresponding coordinates, multiplies their sides and factors the plane products. For different fixed indices one factor vanishes. The side-two cube

```math
\tau(a,b,c)=(-1)^{ab+bc+ca}
```

works because flipping any bit leaves a product equal to a nonconstant character of the other two. Thus it suffices to prove $C(2n)$ for every odd $n$ and then double as often as needed.

## 2. How the two parts fit together

Write $M(h)$ for existence of an ordinary Hadamard matrix of order $h$. Write $P_k(t)$ for the existence of a word $A$ of length $t$ with letters in $`\{\pm e_i:i\in[k]\}`$ such that, extending the word by zero outside its interval,

```math
\sum_i \langle A(i),A(i+d)\rangle=0\qquad(d\ne0).
\quad (2)
```

The empty word is allowed. Reading a nonempty word cyclically preserves orthogonality at nonzero shifts. Indeed one adds the sums (2) over a residue class that omits zero.

**Joining lemma.** Let $m=3^j$ with $j\ge1$, $r=3m$ and $g=r^2$. Choose positive integers $u,v,L$ and set $h=Lv$. Suppose

```math
\begin{gathered}
4\mid h,\quad M(L),\quad M(h),\\[2pt]
P_r(ru),\quad 12m^2u\le h^2 .
\end{gathered}
\quad (3)
```

Assume one of the following three sets of additional conditions.

| Case | Parameters | Word | Range |
|---|---|---|---|
| General | $m\le L\le 3m$ | $P_m(u)$ | $v\le u$ |
| Four letters | $m=3,\ L=4$ | $P_4(u)$ | $v\le4u$ |
| Eight letters | $m=9,\ L=16$ | $P_8(u)$ | $v\le4u$ |

These conditions give

```math
\boxed{C\bigl(2(gu+2h)\bigr)}.
\quad (4)
```

Partition each axis into $R$ of size $2gu$ and $S$ of size $4h$. This produces eight boxes. Within each box, we shall make distinct parallel planes orthogonal. Comparing fixed indices in the same part then gives zero on each of the four transverse rectangles. For fixed indices in different parts, the diagram shows the four comparisons on the first axis.

![Two parallel planes, one in each part, compared on their four transverse rectangles.](paper/rectangles.png)

The other axes have the same description after cycling the coordinates. Sections 3–7 prove the lemma. The flexibility of $u$ and $h$ will let us hit each large integer exactly.

## 3. Translates with zero correlations

We need an array of signs on a group whose translates are pairwise orthogonal. Write $\mathbb F_2$ for the bits and $\mathbb F_3$ for the trits. For every $X=\mathbb F_3^l$, $l\ge1$, there is a function

```math
F:X^2\times\mathbb F_2^2\longrightarrow\{-1,1\}
```

invariant under negating the $X^2$ variable, with periodic autocorrelation zero at every nonzero displacement.

For $l=1$, assign to the bit pairs $00,01,10,11$ respectively the four lines $x=0,\ y=0,\ x=y,\ x=-y$ in $\mathbb F_3^2$. For the line $L_{ij}$ put

```math
F((x,y),i,j)=(-1)^{ij+\mathbf 1_{L_{ij}}(x,y)} .
```

At zero bit displacement and nonzero ternary displacement one line is preserved, giving 9. On each other line the two translates are disjoint, giving $9-2\cdot6=-3$. At a nonzero bit displacement each line meets the translated partner in exactly one point, giving $9-2\cdot4=1$ before the factors $(-1)^{ij}$. Those factors have zero correlation at this bit displacement.

### Composition

Use a sign form of Turyn composition [4]. If $F,G$ have the stated properties, with ternary variables $x,y$ respectively, put

```math
\begin{aligned}
&2D((x,y),i,j)\\[2pt]
&\quad=(F(x,i,0)+F(x,i,1))G(y,j,0)\\[2pt]
&\quad+(F(x,i,0)-F(x,i,1))G(y,j,1).
\end{aligned}
```

Exactly one coefficient is a sign times two. Evenness in the joint ternary variable is preserved. For shifts $(h,b)$ in the ternary variable and first bit of $F$, define

```math
A_{cd}=\sum_{x,i} F(x,i,c)F(x+h,i+b,d).
```

Replacing $(x,i)$ by $(-x-h,i+b)$ shows $A$ is symmetric. The sum of its off-diagonal entries is zero by autocorrelation at last-bit displacement 1. Hence $A$ is diagonal. Form $B$ in the same way for $G$ at shifts $(k,e)$. Expanding the formula for $D$, the diagonality gives

```math
4\mathrm{AC}_D((h,k),b,e)=\mathrm{tr}(A)\mathrm{tr}(B).
```

Each trace is an autocorrelation with last-bit displacement zero. At a nonzero shift one trace vanishes. Iteration and regrouping the ternary coordinates give the claim.

## 4. A rectangular array of vectors

Call a rectangular array orthogonal if distinct parallel planes on every axis are orthogonal. For vector entries use the sum of corresponding dot products. With $k$ the word subscript in the chosen row of the joining lemma, we need an orthogonal array

```math
W:[v]\times\mathbb Z_u\times\mathbb Z_u\longrightarrow\{\pm e_i:i\in[k]\},
```

where $\mathbb Z_u=\mathbb Z/u\mathbb Z$. In the general case read a word for $P_k(u)$ at $t+i+j$ modulo $u$. In each comparison at least one free variable runs through a full period. Distinct indices $t$ remain distinct modulo $u$ since $v\le u$.

### Using four copies of the period

For $k=4,8$, partition the directions into groups of four and label each group by $K=\mathbb F_2^2$. On each group let

```math
\begin{gathered}
L_\alpha e_p=\epsilon(\alpha,p)e_{\alpha+p},\\[2pt]
\epsilon(\alpha,p)=(-1)^{\alpha_1p_1+\alpha_2p_2+\alpha_2p_1}.
\end{gathered}
\quad (5)
```

These signed permutations represent multiplication by the quaternion units up to sign. For $\alpha\ne\beta$, $L_\alpha^T L_\beta$ is skew-symmetric. Indeed the only possible nonzero entries pair $p$ with $p+\alpha+\beta$. Interchanging them changes the exponent by $d_1+d_2+d_1d_2=1$ in $\mathbb F_2$ for $d=\alpha+\beta\ne0$.

Inject $[v]$ into $\mathbb Z_u\times K$, writing $(t,\alpha)$ for an image. With $A$ the word, use

```math
\begin{gathered}
W((t,\alpha),i,j)\\[2pt]
=L_\alpha A(t+(-1)^{\alpha_1}i+(-1)^{\alpha_2}j).
\end{gathered}
\quad (6)
```

Comparisons on $i$ and $j$ vanish by summing over the other cyclic coordinate, for each fixed $(t,\alpha)$. For planes $(t,\alpha)$ and $(s,\beta)$ with $\alpha=\beta$, the shift is $s-t\ne0$.

For $\alpha\ne\beta$, interchange the two arguments of $A$ by a bijection of $(i,j)$. Leave coordinates with equal coefficients unchanged and negate each coordinate with different coefficients. In one negated coordinate, with original coefficient $\delta$ in the first argument, also add $\delta(s-t)$. The two new arguments are the old ones in reverse order. Skew-symmetry in (5) now makes the sum its own negative.

For example, take $\alpha=00$ and $\beta=10$. The two arguments $t+i+j$ and $s-i+j$ are exchanged by $i\mapsto s-t-i$. The sum therefore contains the two products

```math
\langle L_\alpha A_x,L_\beta A_y\rangle
\quad\text{and}\quad
\langle L_\alpha A_y,L_\beta A_x\rangle
```

with equal multiplicities. They cancel even when $x=y$, in which case each product is zero. This argument allows the last two rows of the lemma to reach $v=4u$.

## 5. The boxes with two or three R indices

Let $X=\mathbb F_3^{j+1}$, so $|X|=r$. Put $a=(1,0,\ldots,0)\in X$, $\phi(x)=(x,-x)$ and $z=\phi(a)$. Use $F$ from Section 3 on $X^2\times\mathbb F_2^2$. For the three axes take

```math
\begin{gathered}
\lambda_1(x)=(x,0),\\[2pt]
\lambda_2(x)=(0,x),\\[2pt]
\lambda_3(x)=(x,x).
\end{gathered}
```

Write $\beta_d$ for the same three maps on bits. Any two different images in either list are complementary subgroups. Each $\lambda_d(X)$ is complementary to $\phi(X)$, since doubling on $X$ is invertible.

Label the parts by

```math
\begin{aligned}
R&=\mathbb Z_u\times X\times X\times\mathbb F_2,\\[2pt]
i&=(w_i,m_i,x_i,b_i),\\[2pt]
S&=\{0,1\}\times[v]\times[L]\times\mathbb F_2,\\[2pt]
s&=(q,t,l,c).
\end{aligned}
```

For $i\in R$ put $\rho_d(i)=(\lambda_d(x_i),\beta_d(b_i))$ and $p_d(i)=(\phi(m_i),0)+\rho_d(i)$. Denote by $\pi$ the permutation adding $a$ to $m_i$.

### The RRR box

Choose a bijection $\nu:\mathbb Z_u\times X\to\mathbb Z_{ru}$. Read a word for $P_r(ru)$ at the sum of the three $\nu(w_i,m_i)$, obtaining $\sigma e_C$ with $C\in X$. Use the sign

```math
\sigma F\left((\phi(C),0)+\sum_{d=1}^3\rho_d(i_d)\right).
\quad (7)
```

In a comparison on axis $d$, fix the three outer pairs $(w,m)$ on each side. The two free $(x,b)$ pairs run bijectively through the domain of $F$. Thus only equal translates contribute. Complementarity forces the fixed $x,b$ and the word directions to agree. Summing over the other two outer pairs now gives a constant times the periodic word correlation. This vanishes if the fixed outer pairs differ.

### Offsets for one S index

Choose $k$ distinct rows $M_D$ of a Hadamard matrix of order $L$. We need offsets $\eta_D,\mu_l\in X^2$ such that

```math
(D,l,q)\longmapsto\eta_D+\mu_l+qz
\quad (8)
```

is injective. For $k\le m$, take injections $f:[k]\to\mathbb F_3^j$, $b:[L]\to X$ and use $\eta_D=((0,f(D)),0)$, $\mu_l=(0,b(l))$. The first trit gives $q$. Subtract $qz$ to recover the other two indices. This includes $k=8$ at $m=9$.

### The special offsets and the SRR boxes

For $m=3,k=L=4$, write an element of $X^2$ as four trits. The first trit of each offset is zero. In the remaining three positions use the lists

```math
\begin{gathered}
\eta:\ 000,\ 100,\ 010,\ 001,\\[2pt]
\mu:\ 000,\ 121,\ 202,\ 110 .
\end{gathered}
```

Here are the sums modulo three, with the rows indexed by $\eta$.

```math
\begin{pmatrix}
000 & 121 & 202 & 110\\[2pt]
100 & 221 & 002 & 210\\[2pt]
010 & 101 & 212 & 120\\[2pt]
001 & 122 & 200 & 111
\end{pmatrix}
```

The sixteen sums are distinct. Since $z=(1,0,-1,0)$, this verifies all 32 cases of (8).

Put the $S$ index on axis $d$ and let $e,f$ be the next two axes in cyclic order. For $i,j\in R$ on $e,f$ read $W(t,w_i,w_j)=\sigma e_D$. Set

```math
\begin{aligned}
&B_d(s,i,j)\\[2pt]
&\quad=\sigma M_D(l) F\bigl(p_e(i)+p_f(j)\\[2pt]
&\qquad+(\eta_D+\mu_l+qz,\\[2pt]
&\qquad\qquad\beta_d(c)+\beta_e(1))\bigr).
\end{aligned}
\quad (9)
```

**Comparison on the S axis.** Fix both $w$ indices and both $m$ indices. The two free $(x,b)$ pairs again pass through the whole domain of $F$. Equality of the translates forces $D,l,q,c$ to agree by (8) and the bit component. The product of the two matrix entries is now 1. Summing over $w_i,w_j$ gives the plane product of $W$, up to a constant.

**Comparison on an R axis.** Take axis $e$. Fix $t,w_j,q,l$ and sum over $m_j,x_j,b_j,c$. The maps $\phi,\lambda_f$ and $\beta_f,\beta_d$ give a bijection onto the domain of $F$. Equality of translates is independent of $l$, so summing over $l$ eliminates unequal letters by orthogonality of the rows $M_D$. At equal letters, equality of $p_e$ forces equality of the fixed $m_i,x_i,b_i$. What remains is the comparison in $W$ at the two fixed $w_i$ values. Interchanging $e,f$ gives the other axis.

**Comparison against (7).** On an $RR$ rectangle, fix the free outer pairs. The two free $(x,b)$ pairs give an entire autocorrelation. The remaining bit offsets lie in the two disjoint cosets $\beta_d(\mathbb F_2)$ and $\beta_d(\mathbb F_2)+\beta_e(1)$, so it vanishes.

**Positive shift.** Write $s_0=(t,l,c)$. Adding $a$ to either free $m$ index adds precisely $z$ in (9). Thus

```math
\begin{aligned}
&B_d((1,s_0),i,j)\\[2pt]
&\quad=B_d((0,s_0),\pi i,j)\\[2pt]
&\quad=B_d((0,s_0),i,\pi j).
\end{aligned}
\quad (10)
```

## 6. Matrices for the remaining boxes

Regroup $R$ as triples $(x,b,d)$, where $x\in\mathbb F_3$ is the first trit of $m_i$, $b=b_i$, and $d$ indexes the remaining $3m^2u$ choices. Now $\pi$ increments $x$. Regroup $S$ as $(q,c,p)$, keeping its two bits and identifying the remaining $h$ choices with

```math
P=K\times\mathbb Z_{h/4},\qquad K=\mathbb F_2^2 .
```

Write $p=(p_K,p_Z)$. Let $N$ be a Hadamard matrix of order $h$ indexed by $P$. The number of pairs $(r_d,l_d)\in P\times\mathbb Z_{h/4}$ is $h^2/4\ge3m^2u$ by (3). Assign distinct pairs to the indices $d$. Define

```math
\begin{gathered}
G_d(p,t)=N(r_d,p)N(p+(0,l_d),t),\\[2pt]
K_{\alpha,d}(p,t)\\[2pt]
=\epsilon(\alpha,p_K)G_d(p+(\alpha,0),t)\\[2pt]
(\alpha\in K).
\end{gathered}
\;\; (11)
```

Every $K_{\alpha,d}$ is a Hadamard matrix, obtained by permuting and signing rows of $N$. The matrices are pairwise orthogonal for the Frobenius inner product. Indeed, if $\alpha$ or $l_d$ differs, the sum on $t$ pairs distinct rows of $N$ at each $p$. When both agree, the sum on $p$ tests the two rows indexed by $r_d$.

For fixed $d$ and $\alpha\ne\beta$, abbreviate $K_{\alpha,d},K_{\beta,d}$ by $A,B$. Then

```math
\begin{gathered}
AB^T+BA^T=0,\\[2pt]
A^TB+B^TA=0.
\end{gathered}
\quad (12)
```

For the second identity the row actions are the transposes of (5), applied independently at each fixed $p_Z$. Their relative action is skew. In the first identity $G_dG_d^T=hI$ and the relative action in the opposite order is also skew. Indeed, for orthogonal matrices $U,V$, conjugating $U^TV+V^TU=0$ by $U$ gives $VU^T+UV^T=0$.

### Two small sign matrices

For bits $b,c,c'$ put $T_b(c,c')=(-1)^{c+bc+(c+b)c'}$. Explicitly,

```math
T_0=\begin{pmatrix}1&1\\-1&1\end{pmatrix},\qquad
T_1=\begin{pmatrix}1&-1\\1&1\end{pmatrix}.
```

They are Hadamard, are Frobenius orthogonal to each other, and are both orthogonal to each of the two matrices $\tau(a,\cdot,\cdot)$. These facts follow by multiplying four entries at a time.

## 7. The RSS and SSS boxes

For $\omega\in\mathbb F_3$ let $\alpha(\omega)$ be $00,10,01$ at $0,1,2$ respectively. For the box having its single $R$ index on any chosen axis, read the other axes in cyclic order. Set

```math
\begin{gathered}
A((x,b,d),(q,c,p),(q',c',p'))\\[2pt]
=(-1)^{q+q'} T_b(c,c')K_{\alpha(\omega),d}(p,p'),\\[2pt]
\omega=(-1)^b(x+q+q')\in\mathbb F_3 .
\end{gathered}
\quad (13)
```

The remaining box, on three $S$ indices, is the product

```math
\begin{gathered}
\tau(q_1,q_2,q_3)\tau(c_1,c_2,c_3)\\[2pt]
\cdot N(p_2,p_3)N(p_1,p_2)N(p_1,p_3).
\end{gathered}
\quad (14)
```

For the three matrix factors in (14), a comparison on the first axis cancels $N(p_2,p_3)^2$ and separates into two row products. The second axis gives a row and a column product, and the third gives two column products. This proves orthogonality of (14). Its comparisons with (13) on an $SS$ rectangle vanish by the last property of $T_b$.

**The R axis of (13).** For fixed $q,q'$ the plane comparison separates into two Frobenius products. The small matrices force equal $b$. The large matrices then force equal $d$ and equal $x$.

**An S axis of (13).** Sum over the opposite binary coordinate $c'$ first. This forces equal $c$. If the two $q$ values also agree, summing over $p'$ forces equal $p$. Otherwise set $s=q+q'$ and $t=\widetilde q+q'$ in $\mathbb F_3$, so $s\ne t$. The two matrix labels are different. The involution

```math
(x,b)\longmapsto(-x-s-t,1-b)
```

exchanges the two labels, leaving the other factors of the summed product unchanged. Their contributions cancel by the first identity in (12). For the other $S$ axis the second identity applies.

**Joining the boxes.** Changing either $q$ from 0 to 1 in (13) acts by $\pi$ on its $R$ index and negates the sign. On either mixed transverse rectangle the two factors are (9) and (13). Hold all indices fixed except the free $R$ index $i$ and the bit $q$ of the free $S$ index. Write $A_q(i)$ and $B_q(i)$ for the two factors. We have $A_1(i)=-A_0(\pi i)$ and $B_1(i)=B_0(\pi i)$ by (10), so

```math
\begin{aligned}
&\sum_{q=0}^1\sum_{i\in R} A_q(i) B_q(i)\\[2pt]
&\quad=\sum_{i\in R}\bigl(A_0(i)B_0(i)\\[2pt]
&\qquad-A_0(\pi i)B_0(\pi i)\bigr)=0 .
\end{aligned}
```

This completes the four comparisons of Section 2 and proves the joining lemma.

## 8. Complementary pairs and four directions

Use a Laurent variable $z$, with $\overline z=z^{-1}$ and $U^*=\overline U^T$. For a vector word write $U(z)=\sum_i U_i z^i$. Then $U^*U$ records its autocorrelations. For a word of length $t$ write $`U^\#=z^{t-1}\overline U`$ for its reversal. We suppress the variable when clear.

A binary Golay pair [5] is a column $U$ of two sign polynomials of length $t$ with $U^*U=2t$. The following pairs of lengths $1,10,26$ have minus signs given by the set bits of the masks

```math
(0,0),\quad (172,772),\quad (2534680,60622224)
```

respectively, starting with bit zero. Substitution checks all 34 positive lags. Concatenating $(A\Vert B,A\Vert(-B))$ doubles the length of a pair $(A,B)$.

For the product of a pair $(P,Q)$ of length $a$ and $U$ of length $b$, write $J(x,y)=(y,-x)$. Concatenate the blocks $P_iU$ when $P_i=Q_i$ and $`P_i JU^\#`$ otherwise. Indeed $`U^*JU^\#=0`$ and both block types have norm polynomial $2b$. The two outer coefficient words $(P+Q)/2,(P-Q)/2$ have total norm polynomial $a$. Thus the result is a pair of length $ab$. In particular each element of the following set is a Golay length, allowing also the empty pair.

```math
\begin{gathered}
G_j=\{0\}\cup\{2^i s:0\le i < j,\\[2pt]
s\in\{1,10,26,100,260\}\}.
\end{gathered}
```

Identify the sign pairs $(1,1),(1,-1)$ with the two coordinate directions and their negatives with the opposite directions. Dot products of sign pairs are twice the corresponding dot products of directions. A Golay pair therefore gives $P_2(t)$.

### The two inputs to Yang multiplication

A normal input of length $a$ consists of a sign word $P$ and two words $Q,H$ over $`\{0,\pm1\}`$. Exactly one of $Q_i,H_i$ is nonzero at each position. The support of $Q$ is invariant under reversal. We require

```math
\overline P P+\overline Q Q+\overline H H=2a.
```

A Golay pair gives this with $H=0$. We also use the triples $(++-,+0+,0+0)$ and $(+++-+,+000-,0++-0)$, checked directly.

A base input $BS(b,c)$ consists of two columns $U,V$, each of two sign words, of respective lengths $b,c$, with $U^*U+V^*V=2(b+c)$. Two Golay pairs suffice, but only the joint identity is needed.

### Four-direction multiplication

**Lemma.** A normal input of length $a$ and a base input $BS(b,c)$ give $P_4((2a+1)(b+c))$.

We use the first Yang multiplication [6, Section 4]. Here is a polynomial verification. An empty input word represents the zero polynomial, including when reversed. Set $\ell=b+c$, $t=z^{2\ell}$ and

```math
\begin{gathered}
D=\begin{pmatrix}Q&H\\-H^\#&Q^\#\end{pmatrix},\\[2pt]
E=\mathrm{adj}\,D
=\begin{pmatrix}Q^\#&-H\\H^\#&Q\end{pmatrix}.
\end{gathered}
```

Each coefficient of $D,E$ at the $a$ positions is a signed permutation matrix by the support condition. We have

```math
\begin{gathered}
E(z)=z^{a-1}D(z)^*,\\[2pt]
D^*D=E^*E=(\overline Q Q+\overline H H)I,\\[2pt]
E^TJ=JD.
\end{gathered}
```

Use two mutually orthogonal copies of the sign-pair representation. Define the two columns of polynomials in those planes by

```math
\begin{gathered}
A=P^\#(t)U+z^bD(t)V+t^a J U^\#,\\[2pt]
B=z^\ell\big(E(t)U-z^bP(t)V\big)\\[2pt]
\qquad+t^a z^b J V^\# .
\end{gathered}
\quad (15)
```

For each of the first $a$ blocks of length $2\ell$, the first plane holds $b$ then $c$ sign pairs, followed by $b$ then $c$ sign pairs in the second plane. In the last $\ell$ positions the first plane holds $b$ pairs and the second $c$ pairs. Thus every position represents a single signed direction.

Omit the last term of each line for the moment. The coefficient of the mixed product between $U$ and $V$ is zero because

```math
\overline{P^\#(t)}D(t)-E(t)^*P(t)=0.
```

The two unmixed terms contribute $2a(U^*U+V^*V)$. The final terms alone contribute $U^*U+V^*V$. In their cross products with the earlier terms, $`U^*J U^\#`$ and $`V^*J V^\#`$ vanish separately. The two remaining products have common factor $t^az^{-1}$ and sum, after removing it, to

```math
\overline V^T D(t)^*J\overline U+
\overline U^T E(t)^*J\overline V=0
```

by transposing the first scalar and using $J^T=-J$ and $E^TJ=JD$. The conjugate products vanish as well. Hence $A^*A+B^*B=2(2a+1)\ell$. Dividing the inner products by two proves the assertion, including zero-length inputs by the empty-word convention.

## 9. Two finite sums of length sets

For a set $G$ of Golay lengths let

```math
Y(G)=\{(2a+1)(b+c):a,b,c\in G\}.
```

By (15) these lengths admit four directions. If $P_k(t)$ and $P_l(u)$ hold, concatenate the words in disjoint subspaces to obtain $P_{k+l}(t+u)$. Every product across the join vanishes. We use the finite inclusions

```math
\begin{aligned}
{[15000]}&\subset Y(G_{14})+Y(G_{14}),\\[2pt]
{[500000]}&\subset Y(G_{19})+Y(G_{14})\\[2pt]
&\qquad+\{0,1\}.
\end{aligned}
\quad (16)
```

Here plus denotes a sum of sets. The last singleton letter needs just one direction. Thus $P_8(t)$ holds for $t<15000$ and $P_9(t)$ for $t<500000$.

Here is a precise way to check (16). To store $Y(G)\cap[N]$, start with zero and set bit $(2a+1)(b+c)$ for all triples in $G^3$ whose value is below $N$. In each row take the bit set $A$ for the first summand. In the second row replace $A$ by its bitwise union with $A$ shifted left once. For the elements $i$ of the second summand in increasing order, take the bitwise union of $A$ shifted left by $i$. Stop when the low $N$ bits are all set.

| $N$ | First set size below $N$ | Second set size below $N$ | Last $i$ needed |
|---:|---:|---:|---:|
| 15,000 | 2,259 | 2,259 | 289 |
| 500,000 | 12,502 | 11,976 | 10,370 |

The Lean check proves that every set bit is attainable before evaluating the two coverage tests.

### Extending to arbitrary lengths

For every odd $k\ge9$ we have

```math
t<2^{k+9}\quad\Longrightarrow\quad P_k(t).
\quad (17)
```

The case $k=9$ follows from (16), since $2^{18}<500000$. For the step from $k$ to $k+2$, lengths below 16 are already covered. Otherwise take a power of two $s$ with $16s\le t<32s$. The largest of $16s,20s,26s$ at most $t$ is a Golay length at least $3t/4$, since each successive ratio is at most $4/3$. It uses two directions, and the remainder is at most $t/4<2^{k+9}$. Concatenation proves (17).

## 10. Ordinary matrices

We use explicit matrix orders in three ways. First, tensor products multiply ordinary Hadamard orders. In particular every power of two is available from the matrix with entries $(-1)^{ij}$ for $`i,j\in\{0,1\}`$.

### Conference matrices

A conference matrix of order $b$ has zero diagonal, signs elsewhere and $CC^T=(b-1)I$. For an odd prime power $q$ take the field $\mathbb F_q$ and its quadratic character $\chi$, with $\chi(0)=0$. On $`\{\infty\}\cup\mathbb F_q`$ set

```math
\begin{gathered}
C_{xy}=\chi(x-y),\quad C_{\infty y}=1,\\[2pt]
C_{x\infty}=\chi(-1),\quad C_{\infty\infty}=0
\end{gathered}
```

for finite $x,y$. The finite character sum is zero. For $x\ne y$, the map $t\mapsto(x-t)/(y-t)$ on $t\ne y$ runs bijectively through the field omitting 1. Thus the finite part of the row product is $-1$, canceled at infinity. Also $C^T=\chi(-1)C$. For $q\equiv3\pmod4$, $C+I$ is Hadamard. For $q\equiv1\pmod4$, the symmetric case, use

```math
\begin{pmatrix} C+I & C-I \\ C-I & -C-I\end{pmatrix}.
```

These are the two Paley constructions. Their identities follow by block multiplication.

### Four circulants

From $P_4(t)$ with $t>0$ obtain $M(4t)$. Replace each letter by the corresponding signed column of the order-four matrix with diagonal $-1$ and all other entries $1$. Its four rows of output, $a,b,c,d$, have total periodic autocorrelation zero at every nonzero shift. For a row $f$ put $F_{xy}=f(x-y)$ on $\mathbb Z_t$ and let $R$ be the permutation $x\mapsto-x$. Use the Goethals–Seidel array

```math
\begin{pmatrix}
 A&BR&CR&DR\\[2pt]
 -BR&A&-D^TR&C^TR\\[2pt]
 -CR&D^TR&A&-B^TR\\[2pt]
 -DR&-C^TR&B^TR&A
\end{pmatrix}.
```

All circulants, including their transposes, commute and $RF=F^TR$. Hence in the row Gram matrix the off-diagonal blocks cancel in pairs. Each diagonal block is $AA^T+BB^T+CC^T+DD^T=4tI$ by the periodic correlation identity.

### An odd part with a variable power of two

We use the following case of Verma’s construction [7, Lemma 4.1 and Theorem 4.2].

```math
\begin{gathered}
P_k(a)\quad\Longrightarrow\quad M\big(2^e(2a+1)\big)\\[2pt]
\text{for every }e\ge k+1.
\end{gathered}
\quad (18)
```

For $N=2^{k+1}$ construct sign matrices $T_s$ of order $N$. The symbols are a central symbol and two partners for each of $k$ directions. Write $\bar s$ for the involution fixing the center and exchanging partners. We want

```math
\begin{gathered}
T_s^T=T_{\bar s},\\[2pt]
T_sT_t+T_tT_s=2N I\,\mathbf 1_{\bar s=t}.
\end{gathered}
\quad (19)
```

Maintain two auxiliary symmetric sign matrices $A,B$ of square $NI$, anticommuting with one another. Require $A$ to anticommute with every $T_s$ and $B$ to commute with every $T_s$. Put

```math
\begin{gathered}
U=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\\[2pt]
V=\begin{pmatrix}1&-1\\-1&-1\end{pmatrix},\\[2pt]
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\end{gathered}
```

Start at $k=0$ with $T_0=U$, $A=V$, $B=U$. At each step replace the old symbols by $U\otimes T_s$, add the partners $I_2\otimes A\pm J\otimes B$ and replace $(A,B)$ by $(V\otimes B,V\otimes A)$. The new partners have disjoint diagonal and off-diagonal blocks of signs. They square to zero and their two ordered products add to $4NI$. Each anticommutes with the old lifted symbols because $AT_s=-T_sA$, $BT_s=T_sB$ and $UJ=-JU$. The other relations follow from $U^2=V^2=2I$, $J^2=-I$ and pairwise anticommutation of $U,V,J$. This proves (19).

On $\mathbb Z_{2a+1}$ put the central symbol at 0. If the word has letter $\sigma_i e_{r_i}$ at position $i$, put the partners belonging to $r_i$ at $i+1$ and $-(i+1)$ in a fixed order, both with sign $\sigma_i$. Let $B_x$ denote the signed matrix at $x$. The block circulant with blocks $B_{x-y}$ is symmetric. In its square the block at displacement $h$ is

```math
\tfrac12\sum_x(B_xB_{h-x}+B_{h-x}B_x).
```

Write $B_x=s_x T_{r(x)}$. Then $s_{-x}=s_x$ and $r(-x)=\overline{r(x)}$. By (19) the displayed matrix equals

```math
NI\sum_x s_xs_{x-h}\mathbf1_{r(x)=r(x-h)} .
```

This is $NI$ times the cyclic dot-product correlation of the signed symbols at shift $h$. The two halves use disjoint symbols, and the center occurs once. Each half contributes zero at every nonzero displacement by (2). The square is $N(2a+1)I$, proving (18) by further doubling.

## 11. The unbounded range

For the general row of the joining lemma take $g=(3m)^2$ and $m\le L\le 3m$, with $4\mid L$ and $M(L)$. Choose $b$ with $g\le Lb$ and set $c=2+b$. Suppose that every residue class modulo $g$ contains an $h_0\in[D,E]$ with $M(h_0)$ and $L\mid h_0$. Require $D>0$ and

```math
8cE\le3D^2 .
\quad (20)
```

For $n\ge cE$, take the largest $p\ge0$ with $2^pcE\le n$. As $g$ is odd, choose the residue so that $h=2^p h_0$ satisfies $2h\equiv n\bmod g$. We then have $M(h)$ and

```math
ch\le n,\qquad 4n<2^p8cE\le 2^p3D^2\le3h^2 .
```

Set $u=(n-2h)/g$, $v=h/L$. Then $u\ge bh/g\ge v$ and $12m^2u=4(n-2h)/3\le h^2$. Thus only $P_m(u)$ and $P_{3m}(3mu)$ remain to apply (4).

### Grids for all scales

For $j\ge0$ take $2^{10j+37}\le n<2^{10j+47}$ and put

```math
\begin{gathered}
m=3^{j+3},\quad L=2^{1+\lfloor\log_2 m\rfloor},\\[2pt]
b=9m,\quad e=4j+10,\\[2pt]
B=g2^e,\quad D=2B,\quad E=4B.
\end{gathered}
```

We have $m<L\le2m$, $L\mid 2^e$ and $M(L)$. The orders $h_0=2^e(2a+1)$ for $g\le a<2g$ occupy every residue exactly once and lie in $[D,E]$. Since $m\le2^{2j+6}$, we have $a<2g<2^{4j+18}$. Apply (17) with $k=4j+9$ and then (18) to obtain $M(h_0)$.

For clarity, $2^e$ is invertible modulo $g$ and increasing $a$ by one changes $h_0$ by $2^{e+1}$. Thus the full interval of $g$ consecutive values of $a$ gives distinct residues. The word bound in this step applies to $a$ because $(4j+9)+9=4j+18$, and (18) applies with $e=(4j+9)+1$.

Inequality (20) reduces to $8c\le3B$, immediate from $B=9m^2 2^e$. The lower endpoint works since

```math
cE\le396m^3 2^e\le396\cdot2^{10j+28}<2^{10j+37}.
```

Finally $m\ge10j+27$ by induction and $g\ge2^{11}$. Hence $u\le n/g<2^{10j+36}\le2^{m+9}$ and $3mu\le n<2^{3m+9}$. This gives both words by (17), and covers every $n\ge2^{37}$.

## 12. A finite supply of ordinary orders

Here and below, the finite tests are part of the proof. We specify their inputs and the exact sets tested. The Lean files implement the tests by reduction of integer expressions. A second implementation in Python gives a short way to reproduce the calculations.

### Additional base sequences

Let $I$ be the set of indices $j$ in this table. The other four columns give the minus-sign masks of a $BS(j+1,j)$, in the convention of Section 8. We use eleven examples found by search and nine numerical examples from Đoković [8–10].

| $j$ | $A$ | $B$ | $C$ | $D$ |
|---:|---:|---:|---:|---:|
| 3 | 6 | 1 | 0 | 2 |
| 5 | 17 | 2 | 9 | 3 |
| 6 | 41 | 2 | 25 | 7 |
| 7 | 19 | 10 | 18 | 14 |
| 9 | 20 | 109 | 185 | 59 |
| 11 | 26 | 371 | 178 | 334 |
| 12 | 218 | 2169 | 653 | 273 |
| 14 | 6188 | 2537 | 597 | 4025 |
| 15 | 11235 | 15754 | 294 | 1622 |
| 18 | 249450 | 353472 | 81672 | 84144 |
| 21 | 28318 | 3186012 | 35602 | 468398 |
| 23 | 96154 | 13514088 | 106790 | 1772426 |
| 24 | 12812186 | 23713072 | 5440368 | 5822624 |
| 29 | 437447308 | 1005124972 | 116616708 | 125475892 |
| 30 | 1027713414 | 1414557132 | 243564852 | 532172310 |
| 33 | 3380210256 | 11127593912 | 7795507736 | 4344030862 |
| 34 | 16317177802 | 22721676480 | 1642445796 | 7782611506 |
| 36 | 66824070418 | 90826395576 | 19063377876 | 28075443744 |
| 38 | 244030172610 | 354267580264 | 111844697990 | 63890272844 |
| 39 | 345925968588 | 1091805454264 | 131972281088 | 75926849400 |

To check a row, let $f(M,h)=(-1)^{\lfloor M/2^h\rfloor}$ and put

```math
R(M,l,k)=\sum_{0\le i < l-k} f(M,i)f(M,i+k).
```

For every row and $1\le k\le j$ direct evaluation gives

```math
\begin{aligned}
&R(A,j+1,k)+R(B,j+1,k)\\[2pt]
&\quad+R(C,j,k)+R(D,j,k)=0.
\end{aligned}
```

These identities are precisely the joint norm condition of Section 8, since negative lags give the same values and the zero lag counts the entries.

### The two sets used for coverage

Let $\mathcal S$ be the numbers from 0 to 50,000 inclusive in

```math
\begin{aligned}
&Y(G_{16})\ \cup\ \{(2a+1)(2j+1):\\[2pt]
&\qquad a\in G_{16}\cup\{3,5\},\ j\in I\}.
\end{aligned}
```

Thus every $u\in\mathcal S$ satisfies $P_4(u)$ by (15). Define $\mathcal A$ to consist of the integers $1\le z\le50000$ satisfying at least one of the following relations.

```math
\begin{gathered}
z=2^i u\quad (u\in\mathcal S,\ 0\le i\le3),\\[2pt]
4z=2^i(p+1)\\[2pt]
(p\text{ an odd prime},\ 0\le i\le4).
\end{gathered}
```

Every $z\in\mathcal A$ gives $M(4z)$ by Section 10. When $p\equiv1\pmod4$, divisibility by four forces $i\ge1$, as needed in the symmetric Paley case. Enumeration gives 4,835 members of $\mathcal S$ and 24,391 members of $\mathcal A$.

## 13. Covering the interval down to one million

Use the following two rows of Section 11. The last column is the lower endpoint $cE=(b+2)E$.

| $m$ | $g$ | $L$ | $b$ | $D$ | $E$ | $cE$ |
|---:|---:|---:|---:|---:|---:|---:|
| 27 | 6561 | 64 | 103 | 32,000 | 3,392,000 | 356,160,000 |
| 9 | 729 | 16 | 46 | 3,840 | 65,536 | 3,145,728 |

Both satisfy (20), $g\le Lb$ and $m\le L\le 3m$. The two values of $L$ are powers of two.

**First row.** The integers $h_0=512d$ for $63\le d\le6623$ lie in $[D,E]$, are divisible by 64 and cover every residue modulo 6561. Write $d=2^i(2a+1)$. Then $a<15000$ and (16) gives $P_8(a)$, so (18) gives $M(h_0)$. For $356160000\le n<2^{37}$ we have $u\le n/6561<2^{36}$ and $81u\le n<2^{90}$. Both words follow from (17).

**Second row.** The finite residue test using Section 12 gives

```math
\begin{gathered}
\{16v\bmod729:240\le v\le4096,\\[2pt]
4v\in\mathcal A\}=[729].
\end{gathered}
\quad (21)
```

For example, to check this start with 729 zero bits. For each indicated $v$ set bit $16v\bmod729$ if $4v\in\mathcal A$. All 729 bits are then set. Take $h_0=16v$, which gives $M(h_0)$. For $3145728\le n<356160000$ we have $u\le n/729<500000$ and $27u\le n<2^{36}$. Apply (16) and (17) respectively.

### The last interval before the finite check

For $1000000\le n<3145728$, use (21) without scaling. Choose $v$ in that range with $32v\equiv n\bmod729$. Then

```math
u=\frac{n-32v}{729},\qquad 1191\le u<4316 .
```

Indeed $729\cdot1191\le 1000000-32\cdot4096$ and $3145728<729\cdot4316$. Thus $v\le 4u$ and $243u\le64v^2$, even at the respective extreme values. Also $u<15000$ and $27u<500000$, giving $P_8(u)$ and $P_{27}(27u)$ by (16) and inclusion of the nine directions. Use the eight-letter case of (4) with $h=16v$.

We have now proved $C(2n)$ for every integer $n\ge1000000$.

## 14. The finite interval

Start with $500000$ zeros indexed by $a=0,\ldots,499999$, representing $n=2a+1$. The last two cases of the joining lemma give the following marking rules.

* For each positive odd $u\in\mathcal S$ with $81u<1000000$ and each $z\in\mathcal A$ with $z\le4u$ and $27u\le4z^2$, mark $n=81u+8z$ if it is in range.
* For each positive odd $u$ with $729u<1000000$ and each positive $v$ with $4v\in\mathcal A$, $v\le4u$ and $243u\le64v^2$, mark $n=729u+32v$ if it is in range.

In the first row $h=4z$ and $9u<500000$. In the second $h=16v$, $u<15000$ and $27u<500000$. This supplies all remaining words using (16).

There are 499,192 marked positions. The other 808 half-orders have maximum 369,095. The following disjoint count tests the remaining entries in the order shown. An odd prime power means $p^e$ with $p$ an odd prime and $e\ge1$. Let

```math
\begin{aligned}
\mathcal T=\{&15,21,33,35,39,55,57,65,77,\\[2pt]
&91,93,111,119,143,\\[2pt]
&165,253,273,455,767\}.
\end{aligned}
```

| First applicable condition on $n$ | Count |
|---|---:|
| $n=1$ | 1 |
| $9\mid n$ | 79 |
| $n$ is a prime power | 269 |
| $2n-1$ is a prime power | 142 |
| $n\in\mathcal T$ | 13 |
| $n=pq$, prime powers $p\le q$, $q\ge17$ | 256 |
| $n=pq$, $p\in\mathcal T$, prime power $q\ge17$ | 48 |

For the first line use $\tau$. If $n=9t$, (16) gives $P_9(t)$, since $t<500000$. Use exactly (7) with $|X|=9$ and a single outer index running through $\mathbb Z_t$ in place of $(w,m)$. There are $18t=2n$ choices on each axis. The same calculation proves orthogonality.

Sections 15–19 justify all the other lines. The table of counts can be reproduced by the finite loops above, independently of the list used in Lean.

## 15. A sign table and three binary masks

Call $`P:[p]^3\to\{\pm1\}`$ a **balanced table** if

* $P(i,j,k)=1$ when any two labels agree,
* $\sum_j P(i,j,k)=1$ for $i\ne k$,
* the product sum of two distinct parallel planes is 1 on every axis.

We show this implies $C(2p)$. A mask $m$ denotes a sign block on bits $a,b,c$, with a minus at triples where bit $a+2b+4c$ of $m$ is set. For a triple of masks $f=(O,Y,H)$ form a cube $V_f$ by placing at the label triple $(i,j,k)$ the block

```math
P(i,j,k)\begin{cases}
O & i=j=k,\\[2pt]
Y & i=k\ne j,\\[2pt]
H & i\ne k.
\end{cases}
\quad (22)
```

Each axis is indexed by a label and a bit. The formula also makes sense for arbitrary real blocks.

### The exceptional lines

On a chosen axis view a block as a matrix with two rows indexed by the fixed bit and four columns indexed by the free bits. Suppose each of the three blocks has row Gram matrix $4I$. The Gram block between two *different* fixed labels of $V_f$ equals

```math
\begin{gathered}
OU^T+UO^T-4I,\\[2pt]
U=\begin{cases}
H&\text{first or third axis},\\[2pt]
Y&\text{second axis}.
\end{cases}
\end{gathered}
\quad (23)
```

For the first axis compare labels $i,i'$. Outside $k=i,i'$ both blocks are of type $H$. Their signed contribution is $-4I$ because the full product sum of $P$ is 1, and each exceptional line has sum 1. On $k=i$, the single $j=i$ gives $OH^T$. All other $j$ together give zero since $\sum_{j\ne i}P(i',j,i)=0$. The other line gives the transpose. The third axis has the same calculation using the two exceptional values of $i$. On the second axis only the two cells $i=k=j$ and $i=k=j'$ are exceptional. Each other cell uses the same block type on both sides, so their total is again $-4I$.

At a common fixed label, distinct bits give zero in each block. For $f=(96,72,40)$ direct evaluation on the eight bit triples gives $4I$ for every individual block Gram and zero in (23) on all three axes. Hence

```math
V=V_{(96,72,40)}
```

is a sign cube satisfying (1).

## 16. Two uses of conference matrices

Let $C$ be a conference matrix of order $p+1$ and fix a distinguished label $\infty$. On the other labels put

```math
Q_{ij}=C_{i\infty} C_{ij} C_{\infty j}.
```

This matrix has zero diagonal and signs elsewhere. Row and column sums are zero by comparison with the distinguished row and column. Distinct rows have inner product $-1$, as do distinct columns, by removing the distinguished entry after normalization.

Define $P(i,j,k)$ to be 1 for $i=k$ and otherwise put

```math
P(i,j,k)=\mathbf1_{i=j}+Q_{ik}Q_{ij}.
\quad (24)
```

The entry and line conditions of Section 15 follow immediately. For $i\ne i'$ the product sum over $j$ at fixed $k$ equals

```math
Q_{ik}Q_{ii'}+Q_{i'k}Q_{i'i}-Q_{ik}Q_{i'k}.
```

This formula gives 1 also at $k=i,i'$, as required by the line condition. Summing over $k$ gives 1. For $k\ne k'$ the product sum over $j$ at fixed $i$ is $1+(p-1)Q_{ik}Q_{ik'}$, including $i=k,k'$. Summing over $i$ gives 1. Symmetry of (24) in $j,k$ gives the last condition. This proves $C(2p)$ directly from a conference matrix of order $p+1$.

Section 10 gives this input for every odd prime power $p$. Moreover, if $C$ is skew, then

```math
\begin{pmatrix} C&C+I\\ C-I&-C\end{pmatrix}
```

is a skew conference matrix by multiplication. Thus $p=2^t(q+1)-1$ works for $q\equiv3\pmod4$ an odd prime power. This supplies eight members of $\mathcal T$.

| $p$ | 15 | 39 | 55 | 111 | 119 | 143 | 455 | 767 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $q$ | 7 | 19 | 27 | 27 | 59 | 71 | 227 | 383 |
| $t$ | 1 | 1 | 1 | 2 | 1 | 1 | 1 | 1 |

### A symmetric conference matrix at the desired side

If $2n-1$ is a prime power, it is $1\bmod4$ since $n$ is odd. Obtain a symmetric conference matrix $C$ of side $s=2n$. As in [1, Theorem A], take $H(i,j,k)=C_{ij}C_{ik}C_{jk}+D(i,j,k)$, where $D$ is $-1$ at three equal labels, 1 at exactly two equal labels and zero otherwise.

The entries of $H$ are signs. For distinct fixed $i,i'$ the product of the two triple-product terms sums to $-(s-2)$, by squaring the row inner product and removing its $s-2$ nonzero diagonal terms. The two $D$ terms have product sum $s-2$, coming from $s-4$ on $j=k$ and the two ordered pairs of $i,i'$ off that diagonal. The mixed products sum to zero. On $j=k$ the triple product vanishes, and on $j=i$ or $k=i$ its sum is a multiple of an off-diagonal row product. Symmetry settles all axes.

## 17. Eleven cyclic tables

For the remaining members of $\mathcal T$ use the orders

```math
\begin{gathered}
21,\ 33,\ 35,\ 57,\ 65,\ 77,\\[2pt]
91,\ 93,\ 165,\ 253,\ 273 .
\end{gathered}
```

At each order $p$ our certificate is a $p\times p$ sign table $T$ on $\mathbb Z_p^2$. The numerical data are part of the proof and are included in the repository under `cubes/lean/Hadamard/Certificates`, one file per order. An equivalent row representation is in `construction/witnesses.json`.

In the integer `bits` with suffix $p$ in each Lean file, bit $px+y$ gives the sign at $(x,y)$, with 1 coding a minus sign. In the row representation, the first row is row zero and the least significant bit of the hexadecimal row integer gives column zero. The data satisfy the following identities.

```math
\begin{gathered}
T(0,x)=T(x,0)=T(x,x)=1,\\[2pt]
\sum_y T(x,y)=1\quad (x\ne0),\\[2pt]
\sum_{x,y} T(x,y)T(x+a,y+b)=1\\[2pt]
\text{for }(a,b)=(t,0),(0,t),(t,t),\\[2pt]
1\le t < p .
\end{gathered}
\quad (25)
```

For a direct verification, compare each binary row $x$ with row $x+a$ rotated so position $y$ reads $y+b$. Add the numbers of differing bits over the $p$ rows, double this count and subtract from $p^2$. This gives 1 in all 3,456 tests. Lean checks the same identities using orbits of simultaneous multiplication by units, with the symmetries themselves verified from the bits.

Set $P(i,j,k)=T(i-k,j-k)$. The sign and line conditions are immediate, and the plane products are exactly the three shift sums in (25), reversing the shift if necessary. Thus all of $\mathcal T$ now has balanced tables. It remains to justify the two product cases of Section 14.

## 18. Multiplication by a prime power

Suppose there is a balanced table $P$ of order $p$ and a word witnessing $P_9(p)$. We will prove $C(2pq)$ for every odd prime power $q\ge17$.

Let $m=2p$ and take $V$ from Section 15. For any real cube $D$ of side $m$, let $G_d(D)$ be its $m\times m$ Gram matrix of parallel planes in direction $d$, for $d=x,y,z$. Give each of the $q+1$ one-dimensional subspaces $s$ of $\mathbb F_q^2$ a sign cube $D_s$ of side $m$. Let $T_x,T_y,T_z$ be the cubes for the spans of $(1,0),(0,1),(1,1)$, respectively. Write $W=\sum_s D_s$. We require, on each axis,

```math
\begin{aligned}
\sum_s G_d(D_s)&=(q+1)m^2I,\\[2pt]
G_d(T_d)&=m^2I,\\[2pt]
G_d(V-T_d)&=G_d(W-T_d).
\end{aligned}
\quad (26)
```

Index each axis by a field label and a position in $[m]$. At field labels $(x,y,z)$ put the whole block $V$ if $(x-z,y-z)=0$, and otherwise put $D_s$ for the unique subspace containing this vector.

### The two kinds of plane comparison

Fix an axis $d$. For a fixed field label on that axis, the two transverse field labels parametrize $\mathbb F_q^2$ bijectively through $(x-z,y-z)$. Thus the Gram matrix within this field label is

```math
G_d(V)+(q-1)\sum_s G_d(D_s)=q^2m^2 I.
```

All ordered pairs of distinct fixed field labels have the same cross product matrix. Indeed a simultaneous change $t\mapsto at+b$ with $a\ne0$ preserves every subspace choice and is transitive on those pairs.

Sum the cross product matrices over **all** ordered pairs, including equal labels. For each transverse pair first sum the cubes over the field label on the fixed axis. The vector $(x-z,y-z)$ runs along an affine line parallel to the subspace assigned to $T_d$. If the transverse labels agree, the line passes through zero, giving the sum $V+(q-1)T_d$. Otherwise it meets every other subspace once, giving $W-T_d$. The total matrix is therefore, with $T=T_d$,

```math
\begin{gathered}
qG_d(V+(q-1)T)+q(q-1)G_d(W-T)\\[2pt]
=q^2G_d(V)+q^2(q-1)G_d(T)\\[2pt]
=q^3m^2I .
\end{gathered}
```

The first equality uses the last equation of (26) and expansion of the two squares. Equal labels already contribute the full total. Hence the common cross product matrix for distinct labels vanishes.

## 19. Eighteen directions suffice

### Six prescribed blocks

For six subspaces use (22) with the following masks. The first three subspaces are the distinguished ones. Each of the last three columns gives the two diagonal entries of (23) divided by four, in bit order $0,1$.

| Block | $O$ | $Y$ | $H$ | $x$ | $y$ | $z$ |
|---|---:|---:|---:|---|---|---|
| $T_x$ | 78 | 78 | 202 | $(0,0)$ | $(1,1)$ | $(0,0)$ |
| $T_y$ | 29 | 92 | 29 | $(1,1)$ | $(0,0)$ | $(1,1)$ |
| $T_z$ | 114 | 58 | 58 | $(0,0)$ | $(1,-1)$ | $(0,0)$ |
| $D_4$ | 249 | 249 | 125 | $(0,0)$ | $(1,1)$ | $(0,0)$ |
| $D_5$ | 163 | 163 | 163 | $(1,1)$ | $(1,1)$ | $(1,1)$ |
| $D_6$ | 228 | 197 | 228 | $(1,1)$ | $(-1,1)$ | $(1,1)$ |

Direct evaluation of the eight bits gives individual mask Grams $4I$ and zero off-diagonals in (23). Thus $T_d$ has the required Gram on axis $d$. At two distinct fixed labels the six contributions sum to $12I$ on every axis.

Let $\widetilde P$ repeat each sign of $P$ on its whole binary block. The six cubes sum to $V-\widetilde P$. Write $W$ for this sum, which the remaining cubes will leave unchanged. For each of the three types, the two row sums of the corresponding mask difference in $V-T_d$, before multiplication by $P$, are both 2 along axis $d$. Subtracting the all-ones vector from each of two such rows preserves their dot product, since $4-2-2=0$. Reinstating the two factors of $P$ and summing gives the last identity of (26).

### Twelve correcting blocks

Take a word $A$ for $P_9(p)$ and put $Z(i,j,k)=A(i+j+k\bmod p)$. Its vector plane products vanish at distinct labels by (2). In eleven dimensions define a signed basis vector at each site of $V$ as follows.

* At bit triples $000,111$ put $Z(i,j,k)$ in the first nine coordinates.
* Elsewhere use the sign of $V$ times one of the last two basis vectors, chosen by the parity of the bit triple.

Distinct fixed bits give orthogonal vectors term by term. For equal fixed bits and distinct fixed labels, just one transverse bit pair has changed the scalar plane product. The old contribution was 1 by the balanced table property, and the new one is zero. Thus the product is $-1$.

Replace the eleven basis vectors by the eleven nonconstant rows of an order-12 Hadamard matrix with first row all ones (use $q=11$ in Section 10 and sign its columns). The twelve coordinates now give twelve sign cubes with sum zero, multiplying all vector inner products by 12. They cancel exactly the excess $12I$ above. The diagonal entries have the correct size because every entry is a sign. Fill the remaining $q+1-18$ subspaces in pairs with $V,-V$. All of (26) follows.

## 20. Conclusion and verification

In each product case of Section 14, the factor $p$ has a balanced table by Sections 16–17. We have $p<500000$, so (16) gives $P_9(p)$. The other factor $q$ is an odd prime power at least 17. Sections 18–19 therefore give $C(2pq)$. This completes the finite interval.

For any even $s>0$ write $s=2^{a+1}n$ with $n$ odd. Sections 11 and 13 cover $n\ge1000000$ and Section 14 and its constructions cover $n<1000000$. Double the side of the resulting cube $a$ times, and then raise the dimension as in Section 1. This proves the theorem.

### Three examples

| Side | Half-order | Data giving the cube |
|---:|---:|---|
| 210 | 105 | $81\cdot1+2\cdot12$, the four-letter case of (4) |
| 306 | 153 | $9\cdot17$, the substitution in Section 14 |
| 518 | 259 | $7\cdot37$, the 38 subspaces in Section 18 |

These orders illustrate different parts of the argument. For instance, at side 518 there are $3\binom{518}{2}=401709$ comparisons. Each has $518^2/2=134162$ agreements.

### Checking the argument

The [repository](https://github.com/Daporan/Hadamard-conjecture-in-3D-and-higher-dimensions) contains the proof in Lean 4, the numerical inputs and an executable construction. The Lean project is in `cubes/lean`. Three declarations state the main results.

* `hadamard_cube_conjecture`, the cube existence statement with all three sums written out.
* `ProjectiveCube.all_orders_and_dimensions`, the equivalence in Section 1.
* `ProjectiveCube.half_agreements`, the same equivalence with an exact count of matching entries.

In the last two statements the dimension parameter counts free coordinates. It is at least two. The finite reductions are proved in Lean. In particular no certificate is accepted on the authority of a search program. The [formalization guide](Formalization.md) pairs the arguments above with their Lean declarations.

To check the numbers independently, run `python3 verification/check.py` from the repository root. The program tests the signs and shifts directly, constructs the length sets, verifies the grids and classifies every unmarked half-order. The [construction](../construction/README.md) also permits a direct check of every plane comparison in the three examples above.

This manuscript and the formalization were prepared with OpenAI Codex.

## References

[1] A. Bahmanian and S. Suda, *Hadamard Hypercubes*, 2026. [arXiv 2605.16722](https://arxiv.org/abs/2605.16722).

[2] M. González-Regadera and R. M. Falcón, *A computational framework for multidimensional loop-cocyclic Hadamard matrices*, 2026, p. 2. [arXiv 2609.18380v1](https://arxiv.org/abs/2609.18380v1).

[3] V. Krčadinac, M. O. Pavčević and K. Tabak, *Three-dimensional Hadamard matrices of Paley type*, Finite Fields and Their Applications, 2023. [DOI 10.1016/j.ffa.2023.102306](https://doi.org/10.1016/j.ffa.2023.102306).

[4] M. Muzychuk and Q. Xiang, *Symmetric Bush-type Hadamard matrices of order* $4m^4$ *exist for all odd* $m$, Theorem 3.3. [arXiv math/0501026](https://arxiv.org/abs/math/0501026).

[5] M. J. E. Golay, *Complementary series*, IRE Transactions on Information Theory 7 (1961), 82–87. [DOI 10.1109/TIT.1961.1057620](https://doi.org/10.1109/TIT.1961.1057620).

[6] D. Ž. Đoković, *Hadamard matrices from base sequences: An example*, 2010, Section 4, equation (4.2). [arXiv 1002.4008](https://arxiv.org/abs/1002.4008).

[7] H. Verma, *Skew and symmetric Hadamard matrices with a prescribed odd part*, 2026, Lemma 4.1 and Theorem 4.2. [arXiv 2612.27940](https://arxiv.org/abs/2612.27940).

[8] D. Ž. Đoković, *Classification of near-normal sequences*, 2009, Table 1. [arXiv 0903.4390](https://arxiv.org/abs/0903.4390).

[9] D. Ž. Đoković, *On the base sequence conjecture*, 2010, Proposition 2.1 and Tables 3, 4, 7, 8. [arXiv 1003.1454](https://arxiv.org/abs/1003.1454).

[10] D. Ž. Đoković, *Small orders of Hadamard matrices and base sequences*, 2010, Section 2. [arXiv 1008.2043](https://arxiv.org/abs/1008.2043).

[11] A. Bahmanian and S. Suda, *A Hadamard Cube of Order 22*, 2026. [arXiv 2610.01065](https://arxiv.org/abs/2610.01065).

### Materials for replication

The [repository](https://github.com/Daporan/Hadamard-conjecture-in-3D-and-higher-dimensions) includes the eleven tables of Section 17, guidance on checking the proof with independent kernels and a short alternative proof for dimension at least four. The [source notes](../research-notes/Prior-work.md) identify all twenty base sequences in Section 12 and give more context for the question.
