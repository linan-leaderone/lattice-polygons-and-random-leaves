# Lean verification

[Project overview](../README.md) · [Entry point](../Research.lean) · [Module output](modules.txt) · [Signatures and axiom output](entry.txt)

## Recorded run

On 2026-12-20 UTC the 49 source modules in `Research/` were compiled into a fresh output directory using the Windows release of Lean 4.22.0 (commit `ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05`). Mathlib came from [v4.22.0](https://github.com/leanprover-community/mathlib4/tree/79e94a093aff4a60fb1b1f92d9681e407124c2ca) with its pinned dependencies and official compiled cache. The project modules were built from source.

The recorded run invoked `lean -j4 -o` on each source using `LEAN_PATH` for the fresh objects and the prepared dependencies. The cache setup skipped the optional ProofWidgets JavaScript build. The [module transcript](modules.txt) groups the compiler output by dependency chain. An `OK` line records a zero exit code. There are 37 geometry and 12 probability modules.

After compiling the modules, we checked `Research.lean` and saved [the compiler output](entry.txt). We also loaded the project with Lake using local package paths for the same dependency versions, checked the default build target and ran the entry point through `lake env lean` with those compiled modules. The output agreed with the direct check. Local paths, compiled objects and dependency caches are excluded from the repository.

## What the checks say

- All 49 imported modules and the entry point compiled successfully. The source files contain no `sorry`, `admit`, custom axiom declarations or `native_decide`.
- The module logs contain 56 axiom reports. The entry point requests 28 reports on selected results and supporting lemmas. Some results appear in both groups.
- Every reported dependency belongs to `propext`, `Classical.choice` and `Quot.sound`. One entry-point result, `Spider.rooted`, has no axiom dependencies.
- `Plane.lattice_result` has no hypothesis supplying a convergence theorem or a geometric inequality. `Spider.refutation` proves the strict inequality, the order and the branching condition for every integer $u\ge10$.

## Independent reproduction

From a clean checkout with Git and [elan](https://github.com/leanprover/elan) installed, use the commands below. The included Lake manifest pins the dependency revisions.

```sh
lake exe cache get
lake build Research
lake env lean Research.lean
```

The compiler checks the mathematical statements expressed in Lean. Readers assessing the correspondence with the original questions should inspect the definitions linked in the [proof guides](../PROOFS.md), especially the supporting-line convention, area normalization, leaf selection and the distance threshold. The historical search and the model label are outside the scope of the Lean proofs.
