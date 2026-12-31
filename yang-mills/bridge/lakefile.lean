import Lake
open Lake DSL

/-! This library proves the two axioms of the paper, that is, the existence of a `Construction N ε`, from a construction of
four-dimensional Yang–Mills theory whose Lean code is public, and it states the final theorems. The theorems of the paper are
proved in `../lean`. The construction is pinned to the commit below; its Lake package is called `ym_core`. Lean and Mathlib are
the same as there. -/

package «YMFlowBridge» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩
  ]

require YMFlow from "../lean"

require ym_core from git
  "https://github.com/yang-mills-group/OpenAI-YM-20261028" @ "3456e5e75cf8d4cd558955a5c7638fba2d68f464"

@[default_target]
lean_lib «YMFlowBridge» where
  globs := #[.andSubmodules `YMFlowBridge]

/-- Helper files about the special unitary groups and about the construction; see `Formal/README.md`. Their modules have bare names. The options are
those of the construction. -/
lean_lib «YMFlowFormal» where
  srcDir := "Formal"
  leanOptions := #[⟨`maxHeartbeats, .ofNat 0⟩, ⟨`maxRecDepth, .ofNat 4096⟩]
  roots := #[`Adjoint, `Ambient, `Attach, `Calibrate, `Circle, `Connected, `Cost, `Cut, `Densities, `Descent, `Energy, `Entries, `Family, `FixedResponse, `Flow, `Flux, `Fraction, `Inverse, `Meter, `Modulus, `Native, `Neighborhood, `Physical, `Plaquette, `Plateau, `Poincare, `Power, `Prescribed, `Readings, `Ready, `Response, `Riesz, `Rotate, `Signal, `Simple, `Slope, `SpecialUnitary, `Step, `Supply, `Tracks, `Tuning, `Words]

/-- The comparators (`../comparator/Comparator/<Key>/`). They are built here, because the solutions import this library. -/
lean_lib «YMFlowComparator» where
  srcDir := "../comparator"
  globs := #[.andSubmodules `Comparator]
