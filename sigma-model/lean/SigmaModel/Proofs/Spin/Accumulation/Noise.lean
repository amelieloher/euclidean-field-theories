module

public import SigmaModel.Proofs.Spin.Accumulation.ScaleBudget

/-! Noise powers for L3755 and L3781. -/

public section

namespace SigmaModel.SpinAccumulation

open Real SpinPredictionBounds

theorem noise_budget {B b M : ℝ} (hB : 1 ≤ B) (hb : 1 ≤ b) (hcomp : B/4 ≤ b)
    (hM : 2 ≤ M) :
    spinNoise b^3 ≤ 4/B ∧ spinNoise b^4 ≤ 16/B^2 ∧
      spinNoise b^5 ≤ 32/B^2*(sqrt B)⁻¹ ∧ b^(-M) ≤ 16/B^2 := by
  have hbp : 0 < b := by linarith
  have hBp : 0 < B := by linarith
  have hg : 0 < spinNoise b := noise_pos hbp
  have hg₁ : spinNoise b ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr hb)
  have hsq : spinNoise b^2 ≤ 4/B := by
    rw [noise_sq hbp,← one_div]
    exact (div_le_div_iff₀ hbp hBp).2 (by linarith)
  have hfour : spinNoise b^4 ≤ 16/B^2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg (spinNoise b)) hsq 2
    convert hh using 1 <;> ring
  have hs : spinNoise b ≤ 2*(sqrt B)⁻¹ := by
    apply (sq_le_sq₀ hg.le (by positivity)).mp
    rw [mul_pow,inv_pow,sq_sqrt hBp.le,← div_eq_mul_inv]
    norm_num
    exact hsq
  refine ⟨?_,hfour,?_,?_⟩
  · rw [show spinNoise b^3 = spinNoise b^2*spinNoise b by ring]
    exact (mul_le_mul hsq hg₁ hg.le (by positivity)).trans_eq (mul_one _)
  · rw [show spinNoise b^5 = spinNoise b^4*spinNoise b by ring]
    exact (mul_le_mul hfour hs hg.le (by positivity)).trans_eq (by ring)
  · calc
      _ ≤ b^(-(2:ℝ)) := rpow_le_rpow_of_exponent_le hb (by linarith)
      _ = spinNoise b^4 := by
        rw [rpow_neg hbp.le,rpow_two, show spinNoise b^4 = (spinNoise b^2)^2 by ring,
          noise_sq hbp,inv_pow]
      _ ≤ _ := hfour

end SigmaModel.SpinAccumulation
