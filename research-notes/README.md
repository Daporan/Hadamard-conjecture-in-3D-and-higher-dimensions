# Why the proof adds two sizes

[Cube proof](../cubes/Proof.md) · [Earlier work and numerical sources](Prior-work.md) · [Direct proof for dimension four](../hypercubes/Proof.md)

## Two obstacles in dimension three

At side $2n$, one can try to make the large array by repeating a small block of signs along translates of a table on $\mathbb Z_n^2$. This gives a useful simplification. The three families of plane comparisons become autocorrelations on three lines of shifts. The price is that all three sets of correlations have to come from **the same table**.

There is also a difficulty with multiplication. Two cubes of sides $2p$ and $2q$ give a cube of side $4pq$ by tensor product. At an odd half-order $pq$ the desired side is $2pq$. The extra factor of two matters. In particular, even a solution at every prime half-order needs another idea to cover all odd half-orders.

## What survives from the table approach

Sections 15–19 of the [paper](../cubes/paper/HadamardCubes.pdf) make a smaller demand on the tables. We need some starting orders and the ability to multiply by a prime power once. For example, a table of order seven and the 38 directions of the projective line over $\mathbb F_{37}$ give the cube of side 518.

There are two reasons the product works.

1. An affine change of field labels takes any ordered pair of distinct fixed labels to any other. This replaces many individual plane comparisons by one sum.
2. Six special directions produce a known error of $12I$ between distinct table labels. Encoding signed vectors by eleven balanced rows of a matrix of order twelve supplies the opposite contribution. Extra directions can be filled in pairs.

This result produces a cube. Iterating the same step would need a new *balanced table* with additional properties. The proof uses the step only when its input is supplied explicitly.

## The change that handles arbitrary factorizations

A partition of **each axis** into two parts gives eight boxes. Shapes of different sizes can now contribute to the same plane comparison. For the two mixed rectangles, a permutation of the free index acts on one factor by shifting an offset and on the other by shifting the same offset and changing the sign. Summing over the free bit gives zero.

![The four transverse rectangles of a comparison between the two parts](../cubes/paper/rectangles.png)

Writing $n=(3m)^2u+2h$ leaves a choice of two sizes. Fix $m$ and choose an ordinary matrix order $h$ with $2h\equiv n\bmod (3m)^2$. The remaining length is then forced. Complementary sequences provide the needed words at that length. Powers of two scale a single list of representatives across many intervals. Eventually the argument scales $m$ as well.

At $n=105$, for example, take $m=3$, $u=1$ and $h=12$. Each axis splits into $162+48=210$ positions. This works even though the three prime factors of 105 do not play separate roles in the construction.

## Why the four-dimensional proof is shorter

Four coordinates can be grouped into two pairs. The location of either pair selects a word to use on the other pair. A partition of a square grid into matchings ensures different words are used when the comparison needs them. Dimension three lacks that second full pair of coordinates. The [six-page proof](../hypercubes/HadamardHypercubes.pdf) makes this symmetry explicit.

## Methods and scope

Arithmetic tensor geometry motivated looking at the plane sums as simultaneous constraints on a single tensor. The proof itself uses finite sums, sign matrices, quaternion actions, complementary sequences, elementary arithmetic and finite fields. It needs no general theorem from arithmetic tensor geometry, no probabilistic local limit theorem and no modularity assumption.

The construction establishes existence for the coordinate hyperplane condition. It leaves questions about additional symmetry, fully cyclic solutions and ordinary Hadamard matrices separate. In particular, none of the arguments assumes that an orthogonal sign cube of side $2n$ contains an ordinary Hadamard matrix of that side.
