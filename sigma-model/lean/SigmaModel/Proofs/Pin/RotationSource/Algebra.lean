module

public import SigmaModel.Proofs.Lift.SourceExpansion.ModelSource

/-! Products and directional derivatives in the expansion of the rotation source,
L4425–L4428. -/

public section

namespace SigmaModel.PinRotationSource

/-- Multiplying two first-order approximations with a common absolute error budget. -/
theorem mul_affine_error {g T a b A B C D : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hT : 0 ≤ T) (ha : |a - (A + g * B)| ≤ T * g ^ 2)
    (hb : |b - (C + g * D)| ≤ T * g ^ 2)
    (hA : |A| ≤ T) (hB : |B| ≤ T) (hC : |C| ≤ T) (hD : |D| ≤ T) :
    |a * b - (A * C + g * (A * D + B * C))| ≤ 6 * T ^ 2 * g ^ 2 := by
  have hg2 : g ^ 2 ≤ 1 := by nlinarith
  have hAg : |A + g * B| ≤ 2 * T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hg]
    nlinarith [mul_le_mul_of_nonneg_left hB hg, mul_le_of_le_one_left hT hg1]
  have hbg : |b| ≤ 3 * T := by
    calc
      _ ≤ |b - (C + g * D)| + |C + g * D| := by
        simpa only [sub_add_cancel] using abs_add_le (b - (C + g * D)) (C + g * D)
      _ ≤ T * g ^ 2 + (|C| + g * |D|) := by
        refine add_le_add hb ((abs_add_le _ _).trans ?_)
        rw [abs_mul, abs_of_nonneg hg]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hD hg,
        mul_le_of_le_one_left hT hg1, mul_le_of_le_one_left hT hg2]
  have h1 := mul_le_mul ha hbg (abs_nonneg _) (by positivity : 0 ≤ T * g ^ 2)
  have h2 := mul_le_mul hAg hb (abs_nonneg _) (by positivity : 0 ≤ 2 * T)
  have h3 := mul_le_mul hB hD (abs_nonneg _) hT
  rw [show a * b - (A * C + g * (A * D + B * C)) =
    (a - (A + g * B)) * b + (A + g * B) * (b - (C + g * D)) +
      g ^ 2 * (B * D) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  simp only [abs_mul, abs_of_nonneg (sq_nonneg g)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg g)]

end SigmaModel.PinRotationSource
