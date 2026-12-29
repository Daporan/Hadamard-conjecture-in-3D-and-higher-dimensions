# Verify the direct construction in dimension four

[Read the proof](../Proof.md) · [Lean source](Hyperplanes.lean) · [Expanded statements](Check.lean) · [Recorded output](../../verification/hypercubes-lean.txt)

This standalone Lean 4 project depends on Mathlib. It proves all positive even sides in dimension four and then raises the dimension. It can be built independently of the cube formalization.

With [elan](https://github.com/leanprover/elan) and Git installed, run the following in `hypercubes/lean`.

```sh
lake exe cache get Check.lean
lake build
lake env bash verify.sh
```

The cache command uses `Check.lean` so it selects the imports of both source files. Pass `--export` after `verify.sh` to export the four principal declarations and check them again with Lean. See the [verification guide](../../verification/README.md) for additional independent checkers.

The last command recompiles both files in order with warnings treated as errors, then replays their declarations with `leanchecker-paranoid` if available or `leanchecker` otherwise. With a matching Mathlib already built and on `LEAN_PATH`, `bash verify.sh` suffices.

## What to inspect

| Declaration | Meaning |
|---|---|
| `FourSpace.dimension_four` | The two-pair construction at side $2n$ |
| `FourSpace.every_even` | Existence in every dimension at least four |
| `FourSpace.classification` | Necessity and sufficiency at side greater than one |
| `at_four` | The four explicit sums for four separate arguments |
| `half_agreements` | Exactly half of each pair of parallel hyperplanes agrees |

In [Check.lean](Check.lean), the displayed dimension in `half_agreements` and `all_orders_and_dimensions` is `d + 1` with `3 ≤ d`. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
