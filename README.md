# Hadamard conjecture in 3D and higher dimensions

[Read the paper](cubes/paper/HadamardCubes.pdf) · [Proof in Markdown](cubes/Proof.md) · [Follow the Lean proof](cubes/Formalization.md) · [Run the verification](verification/README.md) · [Construct an example](construction/README.md)

**For every dimension $d\ge 3$ and every side length $v>1$, a sign array with orthogonal parallel coordinate hyperplanes exists if and only if $v$ is even.**

In three dimensions, fill a cube with $+1$ and $-1$. Pick two different parallel slices and compare them square by square. Exactly half the entries must agree. For a cube of side six, that means 18 agreements and 18 disagreements in each of 45 comparisons across the three directions.

The result covers both $v\equiv 2\pmod 4$ and $v\equiv 0\pmod 4$. This is the $(v,d,d-1)$ condition of [Bahmanian and Suda](https://arxiv.org/abs/2605.16722). [González-Regadera and Falcón](https://arxiv.org/pdf/2609.18380v1#page=2) describe the all-even existence question as open in September 2026. The ordinary two-dimensional Hadamard conjecture remains open.

## How the proof works

Split each axis into two parts, dividing the cube into eight boxes. To compare slices from different parts, split their inner product into four rectangular sums. Two vanish by orthogonality. In each of the other two, a permutation pairs terms of opposite sign.

Complementary sequences and quaternion identities let us vary the box sizes. For side $v=2n$, an arithmetic argument covers every $n\ge 1{,}000{,}000$. A finite calculation and a construction over finite fields cover all smaller odd $n$. Tensoring with a side-two cube handles repeated doubling. A [standard construction](https://arxiv.org/abs/2305.12415) then raises the dimension.

## What Lean verifies

* [`hadamard_cube_conjecture`](cubes/lean/Hadamard/Theorem.lean#L27) spells out the sign condition and the three plane sums.
* [`ProjectiveCube.all_orders_and_dimensions`](cubes/lean/Hadamard/Dimensions.lean#L33) proves the classification for every dimension at least three.
* [`ProjectiveCube.half_agreements`](cubes/lean/Hadamard/Dimensions.lean#L56) states the result by counting equal entries.

The proofs use Lean 4 and Mathlib. The kernel checks the finite computations. The [verification guide](verification/README.md) includes the independent checker results and a [Python calculation](verification/check.py) that recomputes the numerical certificates.

## Try a cube

With Python 3.10 or later, run the following command at the repository root.

```sh
python3 -m construction 6 --slice 0 --check
```

It prints a $6\times6$ slice and checks every pair of parallel planes. The [construction guide](construction/README.md) also works through sides 210, 306 and 518 and shows how to query a single entry at a large order.

## A shorter proof in dimension four and above

A [six-page proof](hypercubes/HadamardHypercubes.pdf) pairs the coordinates and partitions a square grid into matchings. It gives the same classification for $d\ge 4$ independently of the cube construction. [Read in Markdown](hypercubes/Proof.md) · [Standalone Lean proof](hypercubes/lean/Hyperplanes.lean)

## Background and license

[Prior work and numerical sources](research-notes/Prior-work.md) · [Research notes](research-notes/README.md)

This research manuscript and its formalization were prepared with OpenAI Codex. Independent mathematical review is welcome. The code and documentation are released under the [MIT License](LICENSE). Please cite the repository and the version you used.
