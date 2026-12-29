# Construct an array or inspect a plane

The Python implementation evaluates a single entry at any positive even side and dimension at least three. It uses only Python 3.10+ and its standard library. The [Lean proof](../cubes/lean/README.md) establishes existence separately. The Python translation is tested and has no role in the formal proof.

## Try side six

Run the commands below from the repository root.

```sh
python3 -m construction 6 --slice 0 --check
```

```text
Side 6, dimension 3. Reduced half-order 3.
balanced table of size 3.
+ + + + + +
+ - + + + +
+ + + + - -
+ - + + - -
+ + - - + +
+ - - - + +
All 45 comparisons passed with 18 agreements each.
```

`--slice 0` prints the plane with first coordinate zero. The first row contains only plus signs. The plane condition compares **whole planes**. It puts no such condition on individual rows of a plane.

## Query one entry

```sh
python3 -m construction 518 0 1 2
python3 -m construction 518 3 0 257 409 -d 4
```

From Python, call `array(side, dimension)` to obtain a function. Coordinates start at zero.

```python
from construction import array, parameters

H = array(518)
print(H(0, 1, 2))                    # 1
p, doublings = parameters(518)
print(p.describe())                  # projective extension of a size-7 table over F_37
print(doublings)                     # 0

n = 10**40 + 1
K = array(2*n, 5)
print(K(3, 0, 2*n-1, n, 40))
```

The function computes the required letters, field elements and matrix entries on demand. No cube of volume comparable to the large input is allocated. The finite lookup tables and bounded caches are shared within a process. For large sides, avoid `--slice` and `--check`. The former prints an entire square and the latter visits every entry for every direction.

## Three different constructions

All three examples below have odd half-order. They illustrate why both ways of assembling cubes occur in the proof.

| Side | Half-order | Construction | Plane comparisons | Agreements per comparison |
|---:|---:|---|---:|---:|
| 210 | 105 | $105=81\cdot1+2\cdot12$, the eight boxes | 65,835 | 22,050 |
| 306 | 153 | $153=9\cdot17$, substitution into a word of length 17 | 139,995 | 46,818 |
| 518 | 259 | $259=7\cdot37$, the 38 directions over $\mathbb F_{37}$ | 401,709 | 134,162 |

The [example program](../verification/examples.py) checks every entry and every plane comparison at these sides. It produces the [recorded checksums](../verification/examples.txt). To test just one side, run `python3 verification/examples.py 210`. The larger tests can take several minutes.

## How the code follows the proof

* [orders.py](orders.py) removes no factors from large unknown integers. Given an odd half-order it chooses the finite or scaled parameters from the proof. Only small auxiliary orders need trial division.
* [words.py](words.py) implements complementary pairs, Yang multiplication and concatenation with disjoint basis directions. A signed integer $s$ denotes the vector $\operatorname{sgn}(s)e_{|s|-1}$.
* [matrices.py](matrices.py) implements finite fields, conference matrices, Goethals–Seidel arrays and the doubling construction for large orders.
* [boxes.py](boxes.py) evaluates the four types of box in the additive construction and the smaller substitution at multiples of nine.
* [fields.py](fields.py) implements the conference, balanced table and projective constructions.
* [witnesses.json](witnesses.json) is generated from the Lean data by [extract.py](../verification/extract.py). The [provenance notes](../research-notes/Prior-work.md) identify the sources.
* [The public entry point](__init__.py) tensors in the extra factors of two and sums coordinates modulo the side to raise the dimension.

An [independent four-dimensional constructor](../hypercubes/hyperplanes.py) implements the short matching proof. The two constructions may give different signs at the same position.
