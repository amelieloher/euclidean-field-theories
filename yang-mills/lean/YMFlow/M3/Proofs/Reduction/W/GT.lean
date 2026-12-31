module

public import YMFlow.M3.Proofs.Reduction.W.GD

/-!
(Copied from `YMFlow.M3.Proofs.Ward.GT` (proof of l.ward), namespace `YMFlow.M3.Proofs.Reduction`.)
# l.ward, helper: the bundle of the vertices of a space of fields from its data at each `t`

The vertices are the coefficients of `t⁰, t¹, t²` of the derivatives at `A = 0`, as elements of `T3`. The identities of the
bundle follow from those at each small `t`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

omit [DecidableEq Ix] in
/-- The smoothness in `t` of the vertices of an action (no stationarity). -/
structure ActCd (Φ : List (Ix × LieIdx N) → ℝ → ℝ) : Prop where
  cd : ∀ i l, ContDiffAt ℝ 2 (Φ (i :: l)) 0

variable {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ}
  {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

section

variable {wF : Ix × LieIdx N → ℝ} {wG : GLab N → ℝ}

end

end YMFlow.M3.Proofs.Reduction
