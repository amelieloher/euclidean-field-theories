module

public import SigmaModel.Proofs.Compact.MinimumMatch.Prediction

/-! Inverse residual estimate, P2:L1065. -/

public section

namespace SigmaModel.CompactMinimumComparison

/-- An inverse row applied to a residual bounded by a small constant on a
graph ball and a global constant elsewhere, P2:L1065. -/
theorem local_residual_read {X E : Type*} [Fintype X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : X → ℝ) {a A B M e r : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (he : 0 ≤ e) (hd : ∀ y, 0 ≤ d y)
    (hmass : ∑ y, Real.exp (-(a / 2) * d y) ≤ B)
    (k : X → ℝ) (hk : ∀ y, |k y| ≤ A * Real.exp (-a * d y))
    (v : X → E) (hv : ∀ y, ‖v y‖ ≤ M) (hlocal : ∀ y, d y ≤ r → ‖v y‖ ≤ e) :
    ‖∑ y, k y • v y‖ ≤ A * B * (e + M * Real.exp (-(a / 2) * r)) := by
  classical
  let u (y : X) : E := if d y ≤ r then v y else 0
  have hu : ∀ y, ‖u y‖ ≤ e := by
    intro y
    dsimp only [u]
    split
    · exact hlocal _ ‹_›
    · simpa
  have huv : ∀ y, ‖v y - u y‖ ≤ M := by
    intro y
    dsimp only [u]
    split
    · simpa
    · simpa using hv y
  have hdiff := local_row_difference d a A B M r ha hA hM hmass k hk v u huv
    (fun y hy => by simp [u, hy])
  have hsmall : ‖∑ y, k y • u y‖ ≤ A * B * e := by
    calc
      _ ≤ ∑ y, A * Real.exp (-(a / 2) * d y) * e := by
        refine norm_sum_le_of_le _ fun y _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        apply mul_le_mul ((hk y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA))
          (hu y) (norm_nonneg _) (by positivity)
        nlinarith [hd y]
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hA) he
  calc
    _ ≤ ‖(∑ y, k y • v y) - ∑ y, k y • u y‖ + ‖∑ y, k y • u y‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        ((∑ y, k y • v y) - ∑ y, k y • u y) (∑ y, k y • u y)
    _ ≤ _ := (add_le_add hdiff hsmall).trans_eq (by ring)

end SigmaModel.CompactMinimumComparison
