module

public import SigmaModel.Proofs.Compact.MinimumMatch.MinimumInterior

/-! Summation of the residual on an inner patch and its complement, P2:L1074. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- The weighted residual sum from a uniform inner-patch bound and a global bound. -/
theorem residual_mass {X : Type*} [Fintype X] (w R : X → ℝ) (P : X → Prop)
    {a G h B : ℝ} (ha : 0 ≤ a) (hG : 0 ≤ G) (hh : 0 ≤ h)
    (hw : ∀ y, w y ∈ Set.Icc (0 : ℝ) 1) (hR : ∀ y, 0 ≤ R y)
    (hMass : ∑ y, w y ≤ B)
    (hinner : ∀ y, P y → R y ≤ a * h)
    (houter : ∀ y, ¬P y → R y ≤ G ∧ w y ≤ h ^ 2) :
    ∑ y, (w y * R y) ^ 2 ≤ B * (a ^ 2 + G ^ 2) * h ^ 2 := by
  classical
  calc
    _ ≤ ∑ y, ((a ^ 2 + G ^ 2) * h ^ 2) * w y := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : P y
      · have hsmall := (sq_le_sq₀ (hR y) (mul_nonneg ha hh)).2 (hinner y hy)
        calc
          _ ≤ (a ^ 2 * h ^ 2) * w y ^ 2 := by
            rw [mul_pow, ← mul_pow]
            have he := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (w y))
            linarith
          _ ≤ (a ^ 2 * h ^ 2) * w y := by
            exact mul_le_mul_of_nonneg_left
              (by nlinarith [(hw y).1, (hw y).2, mul_nonneg (hw y).1 (sub_nonneg.mpr (hw y).2)])
              (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg G)) (sq_nonneg h))
            (hw y).1
      · obtain ⟨hglobal, htail⟩ := houter y hy
        have hsq := (sq_le_sq₀ (hR y) hG).2 hglobal
        calc
          _ ≤ G ^ 2 * w y ^ 2 := by
            rw [mul_pow, mul_comm]
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ ≤ G ^ 2 * h ^ 2 * w y := by
            rw [mul_assoc, pow_two (w y)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail (hw y).1)
              (sq_nonneg G)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg a)) (sq_nonneg h))
            (hw y).1
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (by ring)

end SigmaModel.CompactMinimumComparison
