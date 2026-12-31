module

public import YMFlow.M3.Proofs.Reduction.W.GV

/-!
(Copied from `YMFlow.M3.Proofs.Ward.GD` (proof of l.ward), namespace `YMFlow.M3.Proofs.Reduction`.)
# l.ward, helper: the derivatives of `𝒟` and the commutator and divergence identities at `A = 0`

`𝒟(k,φ)`, `𝒟_i(k,φ)`, `𝒟_{ij}(k,φ)` and the second derivative of `-log 𝔥` from the vector fields of the links; the
identities at the orders zero and one in `A`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

/-! ## Derivatives of a function of one link coordinate -/

/-! ## The vertices of `𝒟` -/

variable (v : Ix → GLab N → ℝ → Lie N → Lie N) (h : Ix → ℝ → Lie N → ℝ)

variable {v h} {supp : Pt ℤ → Finset Ix}

theorem GaugeV.off1 (g : Lib.Ward.GaugeV_Reduction supp v h) (i : Ix × LieIdx N) {k : Ix × LieIdx N} {φ : GLab N} (hk : k.1 ∉ supp φ.1) (t : ℝ) :
    Lib.Ward.vD1 v i k φ t = 0 := by
  unfold Lib.Ward.vD1; rw [g.off _ _ t hk]; simp

theorem GaugeV.off2 (g : Lib.Ward.GaugeV_Reduction supp v h) (i j : Ix × LieIdx N) {k : Ix × LieIdx N} {φ : GLab N} (hk : k.1 ∉ supp φ.1)
    (t : ℝ) : Lib.Ward.vD2 v i j k φ t = 0 := by
  unfold Lib.Ward.vD2; rw [g.off _ _ t hk]; simp

/-! ## The identities at `A = 0` -/

end YMFlow.M3.Proofs.Reduction
