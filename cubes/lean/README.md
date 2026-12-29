# Verify the cube theorem

[Mathematical proof](../Proof.md) · [Guide to the modules](../Formalization.md) · [Verification records](../../verification/README.md)

## Read the statement first

[Hadamard/Theorem.lean](Hadamard/Theorem.lean) concludes with a proposition over finite index sets and integers.

```lean
theorem hadamard_cube_conjecture (v : ℕ) (hv : 0 < v) (he : Even v) :
    ∃ H : Fin v → Fin v → Fin v → ℤ,
      (∀ i j k, H i j k = 1 ∨ H i j k = -1) ∧
      (∀ a b, a ≠ b → ∑ j, ∑ k, H a j k * H b j k = 0) ∧
      (∀ a b, a ≠ b → ∑ i, ∑ k, H i a k * H i b k = 0) ∧
      (∀ a b, a ≠ b → ∑ i, ∑ j, H i j a * H i j b = 0)
```

[Hadamard/Dimensions.lean](Hadamard/Dimensions.lean) states both the inner-product and agreement-count versions of the classification. The full dimension in these two statements is `d + 1` and the assumption is `2 ≤ d`. Thus the statements begin in dimension three. The bound `1 < v` excludes the vacuous case.

## Build from source

Use [elan](https://github.com/leanprover/elan) and Git. From this directory, `cubes/lean`, run

```sh
lake exe cache get Hadamard.lean
lake build
```

The first command fetches the cached dependencies imported by the root module. Every local source file is still compiled by Lake. The [toolchain](lean-toolchain), [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json) select Lean 4.37.1 and Mathlib v4.37.1. The proof uses no external numerical input at build time. All certificates are present in the Lean sources.

## Replay the kernel checks

```sh
lake env bash verify.sh
```

The script processes the [module list](modules) in dependency order, writes its own compiled files to `.verification` and treats warnings as errors. It uses `leanchecker-paranoid` when available and `leanchecker` otherwise. The root file contains only an import and three axiom reports. With an already built matching Mathlib on `LEAN_PATH` and the Lean binaries on `PATH`, `bash verify.sh` alone suffices.

Expect the three declarations in [Hadamard.lean](Hadamard.lean) to report only `propext`, `Classical.choice` and `Quot.sound`. Several finite proofs use `decide +kernel` on large integers. They can take longer than the surrounding proofs. The script processes one module at a time to limit peak memory.

## Export and recheck the three results

To add the export step, use the following command in place of the replay command above.

```sh
lake env bash verify.sh --export
```

This exports exactly the declarations printed by [Hadamard.lean](Hadamard.lean) and their transitive dependencies to `.verification/all.ndjson`, then checks the result with `leanchecker --from-export`. For independent checking instructions see the [verification guide](../../verification/README.md). The generated export is large and is excluded from version control.

The [independent dimension-four formalization](../../hypercubes/lean/README.md) is a separate Lake project. Its modules are unnecessary for this build.
