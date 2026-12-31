module

public import SigmaModel.Proofs.Step.Long.Chart

/-! Positive-order jet budgets for finite fields (L1836–L1840). -/

public section

namespace SigmaModel.Orbit

/-- The supremum norm combines the positive-order coordinate derivatives without a
factor depending on the number of coordinates. -/
theorem pi_positive_bound {I D E : Type} [Fintype I] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {q : D → I → E} {x : D} {B : ℝ}
    (hB : 0 ≤ B)
    (hs : ∀ i, ContDiffAt ℝ r (fun z => q z i) x)
    (hb : ∀ i j, j ≤ r → 0 < j → ‖iteratedFDeriv ℝ j (fun z => q z i) x‖ ≤ B) :
    ContDiffAt ℝ r q x ∧ ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j q x‖ ≤ B := by
  have hs' : ContDiffAt ℝ r q x := contDiffAt_pi.mpr hs
  refine ⟨hs', fun j hj hjp => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let P : (I → E) →L[ℝ] E := ContinuousLinearMap.proj i
  have he := congrArg (fun A : D [×j]→L[ℝ] E => A v)
    (P.iteratedFDeriv_comp_left hs' (by exact_mod_cast hj))
  change iteratedFDeriv ℝ j (fun y => q y i) x v = (iteratedFDeriv ℝ j q x v) i at he
  rw [← he]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hb i j hj hjp) (by positivity))

end SigmaModel.Orbit
