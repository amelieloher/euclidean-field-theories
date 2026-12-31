module

public import SigmaModel.Proofs.Step.Array.Proof

/-! Vector-valued actions of the prediction splitting of L1776–L1784 and L1833–L1839. -/

public section

namespace SigmaModel.Orbit

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A finite-subsum bound for weighted coefficients bounds their action on any vector field
with the corresponding growth. -/
theorem weighted_action_bound {a w : I → ℝ} {v : I → E} {A B : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B)
    (ha : ∀ S : Finset I, ∑ i ∈ S, w i * |a i| ≤ A)
    (hv : ∀ i, ‖v i‖ ≤ B * w i) :
    Summable (fun i => a i • v i) ∧ ‖∑' i, a i • v i‖ ≤ A * B := by
  have hpos : ∀ i, 0 ≤ w i * |a i| := fun i => mul_nonneg (hw i) (abs_nonneg _)
  have hsum := summable_of_sum_le hpos ha
  have hmajor := hsum.mul_right B
  have hle (i : I) : ‖a i • v i‖ ≤ (w i * |a i|) * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)).trans_eq (by ring)
  have hn := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hn.of_norm, (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hle hmajor).trans ?_)⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (hsum.tsum_le_of_sum_le ha) hB

end SigmaModel.Orbit
