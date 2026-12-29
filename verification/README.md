# Verification

[The three plane sums](../cubes/lean/Hadamard/Theorem.lean#L27) · [General theorem](../cubes/lean/Hadamard/Dimensions.lean#L33) · [Lean guide](../cubes/Formalization.md) · [Numerical results](numerical.txt)

There are two independent Lean projects. The first proves the classification starting at dimension three. The second gives a shorter construction starting at dimension four. Neither needs Python, a search program or a downloaded table of solutions.

## 1. Build and replay the proof

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, run

```sh
cd cubes/lean
lake exe cache get Hadamard.lean
lake build
lake env bash verify.sh --export
```

To check the separate construction, start again in the repository root.

```sh
cd hypercubes/lean
lake exe cache get Check.lean
lake build
lake env bash verify.sh --export
```

The named root files limit each cache download to the imported dependencies. See the [cube](../cubes/lean/README.md) and [hypercube](../hypercubes/lean/README.md) build notes for details.

The check script elaborates the source files with warnings treated as errors and replays the proof modules. The last step exports the main declarations and their dependencies, then checks the result with `leanchecker --from-export`. Generated files stay in `.verification`. Omit `--export` to stop after the module checks.

The statements report only the standard Lean dependencies `propext`, `Classical.choice` and `Quot.sound`. Finite tests use ordinary kernel reduction, including `decide +kernel` on large integers. None uses `native_decide`. The proof projects contain no `sorry` or extra axiom declarations.

## 2. Compare the conclusion with a separate statement

After the export, run the following in `cubes/lean`.

```sh
lake env bash ../../verification/compare.sh
```

[compare.sh](compare.sh) writes a small specification in a separate directory. It imports only Mathlib and lists the three claims to be checked. In the comparator’s input format, each requested claim is written as an `axiom`. These are obligations for the verifier. **The proof never imports the specification.**

In verified comparison mode `con-leche` checks the exported solution, then requires a proof of each requested claim with the matching type. This tests that the conclusion of the proof agrees with a separate description of the signs, index ranges, plane sums and agreement counts. [Comparison result](comparison.txt)

## 3. Replay the export with other checkers

From either Lean project, after the export, run

```sh
lake env bash ../../verification/recheck.sh
```

The [script](recheck.sh) invokes five programs shipped with this Lean toolchain, one at a time. Individual programs can be selected, for example `lake env bash ../../verification/recheck.sh lean4lean nanoda_bin`. The [Nanoda configuration](nanoda.json) allows only the three standard axioms above and treats any additional axiom as an error. Both `con-ron` and `con-leche` run in verified mode. The script limits each to one worker to reduce memory use.

| Check | Cubes | Direct proof for dimension four and above |
|---|---:|---:|
| Lean module replay and export check | [Passed](cubes-lean.txt) | [Passed](hypercubes-lean.txt) |
| `leanchecker-paranoid` on the export | Passed | Passed |
| Lean4Lean | 24,702 | 7,568 |
| Nanoda | 26,028 | 8,269 |
| `con-ron` | 24,705 | 7,571 |
| `con-leche` | 24,705 | 7,571 |

Counts are the declarations reported by each program. The programs use different counting conventions. The [selected checker output](independent.txt) includes the SHA-256 digests of the two exports. Each export was reproduced byte for byte in a second build here. A digest identifies a particular run. A different toolchain can change the serialization.

The runs on 29 December 2026 used Lean 4.37.1 on Linux x86-64, `lean4export` 3.1.0 and [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The replays used local copies of the pinned dependencies. A separate build from a fresh GitHub clone used the committed manifests and retrieved all nine pinned revisions. The cube export is about 145 MiB and the direct proof export about 34 MiB. The larger numerical steps take several minutes. The records omit machine-specific timing lines.

## 4. Recompute the numerical certificates

With Python 3.10 or later, from the repository root, run

```sh
python3 verification/extract.py
python3 verification/check.py
python3 verification/test_construction.py
```

* [extract.py](extract.py) checks that the [JSON data](../construction/witnesses.json) match the integer encodings in the Lean files. Add `--write` to regenerate the JSON.
* [check.py](check.py) reads those data directly. It checks all required shifts, the binary masks, small arrays, complementary sequences, length sets, residue grids and all 500,000 odd half-orders below one million. It computes the remaining cases without using the Lean list of exceptions. [Numerical output](numerical.txt)
* [test_construction.py](test_construction.py) tests the separate Python implementation, including every small choice of construction, the transitions between intervals and entries at very large orders. [Test output](tests.txt)

These three programs need only the standard library. To reproduce the [exhaustive examples](examples.txt), run `python3 verification/examples.py`. It checks sides 6, 210, 306 and 518. For the digest it writes one byte per entry in lexicographic coordinate order, 0 for $+1$ and 1 for $-1$. Individual sides can be selected, for example `python3 verification/examples.py 306`.

The [separate four-dimensional tests](../hypercubes/test_hyperplanes.py) use NumPy. Run `python3 hypercubes/test_hyperplanes.py` without `-O`. The [test output](hypercubes-python.txt) was produced with Python 3.12.14 and NumPy 2.3.5.

## 5. Rebuild the papers

The LaTeX sources and vector figures are included. Run `pdflatex HadamardCubes.tex` twice in [cubes/paper](../cubes/paper), or `pdflatex HadamardHypercubes.tex` twice in [hypercubes](../hypercubes). Rebuilding the papers does not require the optional figure-generation scripts.

These checks concern the formal statements and the supplied data. Judging the exposition, attribution and relationship to prior work calls for mathematical review.
