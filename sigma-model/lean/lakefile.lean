import Lake
open Lake DSL

/-! A formalization of the papers *The two-dimensional O(n) model: running stiffness, mobility and mass* (`../paper-stiffness`)
and *The relaxation time of the two-dimensional O(n) model* (`../paper-relaxation`). The dependencies are pinned to exact commits. -/

package «SigmaModel» where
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
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

/-! Two libraries for proofs only: CoarseGraining is imported in `SigmaModel/Bridge/` and MarkovProcess in
`SigmaModel/Proofs/Process/`, and nowhere else. No definition and no statement uses them. -/

require «CoarseGraining» from git
  "https://github.com/scottnarmstrong/CoarseGraining" @ "310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be"

require «MarkovProcess» from git
  "https://github.com/scottnarmstrong/MarkovProcess" @ "666cda029098a1106914fc9fa7abd1727573284a"

@[default_target]
lean_lib «SigmaModel» where
  globs := #[.andSubmodules `SigmaModel]

lean_lib «Comparator» where
  globs := #[.submodules `Comparator]
