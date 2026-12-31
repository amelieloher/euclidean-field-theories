module

public import SigmaModel.Proofs.Tools.GramNorm.Mean

/-! LowWindowTailBound: linearity of absolutely convergent Wick sums (L2050–L2055). -/

public section

namespace SigmaModel.WindowTail

variable {X X' : Type}

/-- The monomialwise Wick expectation respects subtraction under absolute convergence. -/
theorem gramMean_sub (n : ℕ) (C : X → X → ℝ) {F H : Gram X X'}
    (hF : F.HasMean n C) (hH : H.HasMean n C) :
    gramMean n C (F - H) = gramMean n C F - gramMean n C H := by
  apply MvPowerSeries.ext
  intro k
  let W := fun m : Sym2 (Leg X X') →₀ ℕ =>
    MvPowerSeries.coeff k (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')
  have hf : Summable fun m => MvPowerSeries.coeff m F * W m := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, W, MvPowerSeries.coeff_smul] using hF k
  have hh : Summable fun m => MvPowerSeries.coeff m H * W m := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, W, MvPowerSeries.coeff_smul] using hH k
  simp only [gramMean, map_sub]
  change (∑' m, (MvPowerSeries.coeff m F - MvPowerSeries.coeff m H) * W m) =
    (∑' m, MvPowerSeries.coeff m F * W m) - ∑' m, MvPowerSeries.coeff m H * W m
  simp only [sub_mul]
  exact hf.tsum_sub hh

/-- Covariance is linear in the first factor when the two Wick products are summable. -/
theorem gramCov_sub_left (n : ℕ) (C : X → X → ℝ) {F H A : Gram X X'}
    (hF : F.HasCov n C A) (hH : H.HasCov n C A) :
    gramCov n C (F - H) A = gramCov n C F A - gramCov n C H A := by
  unfold gramCov
  rw [sub_mul, gramMean_sub n C hF.2.2 hH.2.2, gramMean_sub n C hF.1 hH.1]
  ring

/-- Covariance is linear in the second factor under the corresponding summability assumptions. -/
theorem gramCov_sub_right (n : ℕ) (C : X → X → ℝ) {F H A : Gram X X'}
    (hF : A.HasCov n C F) (hH : A.HasCov n C H) :
    gramCov n C A (F - H) = gramCov n C A F - gramCov n C A H := by
  unfold gramCov
  rw [mul_sub, gramMean_sub n C hF.2.2 hH.2.2, gramMean_sub n C hF.2.1 hH.2.1]
  ring

end SigmaModel.WindowTail
