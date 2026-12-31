import Lake
open Lake DSL

/-! A formalization of the paper *The weak-coupling renormalization flow of four-dimensional lattice Yang–Mills theory*
(`../paper`). It proves the theorems of the paper from its two axioms, which are the fields of the structure `Construction`.
The library in `../bridge` proves the axioms. Mathlib, the only dependency, is pinned to an exact commit, which is the one
of the repository used in `../bridge`. -/

package «YMFlow» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

@[default_target]
lean_lib «YMFlow» where
  globs := #[.andSubmodules `YMFlow]
