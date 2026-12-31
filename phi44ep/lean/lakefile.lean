import Lake
open Lake DSL

/-! A formalization of the paper *The long-range φ⁴ model just below its critical dimension* (`../paper`).
Mathlib, the only dependency, is pinned to an exact commit. -/

package «Phi44Eps» where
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

@[default_target]
lean_lib «Phi44Eps» where
  globs := #[.andSubmodules `Phi44Eps]

lean_lib «Comparator» where
  globs := #[.submodules `Comparator]
