# An independent proof for dimension four and above

[Read the paper](HadamardHypercubes.pdf) · [Read in Markdown](Proof.md) · [Verify in Lean](lean/README.md) · [Run the construction](hyperplanes.py)

Pair the four coordinates. Each pair selects a word to use on the other pair. A partition into matchings ensures orthogonality whenever the two fixed positions have distinct grid indices. Two-by-two sign matrices take care of positions that differ only in their binary coordinate.

This gives all even sides directly in dimension four. Summing coordinates modulo the side gives all higher dimensions. For the proof starting in dimension three see [Hadamard cubes](../cubes/Proof.md).

## What the hyperplanes look like

At side six in dimension four, fix the first coordinate at 0 and then at 1. Compare the resulting two cubes of 216 signs at matching positions. In this example their successive square sections have 24, 12, 24, 12, 24 and 12 agreements. Together they give 108 agreements and 108 disagreements.

```python
from hyperplanes import Hypercube

H = Hypercube(6, 4)
counts = [sum(H(0, i, j, k) == H(1, i, j, k)
              for j in range(6) for k in range(6)) for i in range(6)]
print(counts, sum(counts))
```

The equal split holds for every pair on each of the four axes, giving 60 comparisons. Each individual square may have a different count.

## Run an example

From this directory, the arguments after the side are the zero-based coordinates.

```sh
python3 hyperplanes.py 518 3 0 257 409
```

The program prints `1`. It uses only the Python standard library. The separate tests use NumPy.

```sh
python3 test_hyperplanes.py
```

The [test record](../verification/hypercubes-python.txt) includes grid partitions, orthogonal word families, direct integral Gram matrix tests and access to individual entries at large orders. These tests are separate from the [Lean proof](lean/Hyperplanes.lean).

To typeset the note, run `pdflatex HadamardHypercubes.tex` twice in this directory. The [vector figure](matchings.pdf) is included. The optional [figure script](figure.py) uses ReportLab and Liberation Sans.
