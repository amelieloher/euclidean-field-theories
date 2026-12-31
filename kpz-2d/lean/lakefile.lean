import Lake
open Lake DSL

/-! A formalization of three papers: *Weak coupling for the KPZ equation in two space dimensions* (`../paper-weak`),
*Strong coupling for the KPZ equation in two space dimensions* (`../paper-strong`) and *Weak and strong coupling for the
critical two-dimensional stochastic heat flow* (`../paper-shf`). Mathlib, the only dependency, is pinned to an exact commit. -/

package «KPZ» where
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
lean_lib «KPZ» where
  globs := #[.andSubmodules `KPZ]

lean_lib «KPZChallenges» where
  globs := #[.submodules `KPZChallenges]
