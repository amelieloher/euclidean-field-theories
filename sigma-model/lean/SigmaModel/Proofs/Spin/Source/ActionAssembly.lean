module

public import SigmaModel.Proofs.Spin.Source.ActionCovariance

/-!
# Power counting for the three source action insertions
L3484–L3489. The quadratic and quartic connected insertions cost two
noise powers. The integrated residual has two additional powers and
its logarithmic factor is absorbed before the coefficient estimate.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- A common polynomial bound for the first absolute moments of the
leading test and the connected insertions suffices for the true action. -/
theorem action_covariance_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (W s a da f df : X → ℝ) (g M C ε : ℝ) (m : ℕ)
    (hm : m ≤ 2) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hsmall : ε ≤ C * g ^ 2)
    (hfm : (∫ z, |f z| ∂μ) ≤ C * M ^ m)
    (hdfm : (∫ z, |df z| ∂μ) ≤ C * M ^ m)
    (hcov : |scalarCov μ a f| ≤ C * M ^ 6 ∧
      |scalarCov μ a df| ≤ C * M ^ 6 ∧ |scalarCov μ da f| ≤ C * M ^ 6)
    (herr : |scalarCov μ W f - g ^ 2 * scalarCov μ a f| ≤
        ε * (1 + ∫ z, |f z| ∂μ) ∧
      |scalarCov μ W df - g ^ 2 * scalarCov μ a df| ≤
        ε * (1 + ∫ z, |df z| ∂μ) ∧
      |scalarCov μ s f - g ^ 2 * scalarCov μ da f| ≤
        ε * (1 + ∫ z, |f z| ∂μ)) :
    let B := (2 * C + C ^ 2) * g ^ 2 * M ^ 6
    |scalarCov μ W f| ≤ B ∧ |scalarCov μ W df| ≤ B ∧ |scalarCov μ s f| ≤ B := by
  intro B
  have h₆ : 1 ≤ M ^ 6 := one_le_pow₀ hM
  have hpow : M ^ m ≤ M ^ 6 := pow_le_pow_right₀ hM (by omega)
  have H (x y t : ℝ) (ht : 0 ≤ t) (htm : t ≤ C * M ^ m)
      (hy : |y| ≤ C * M ^ 6) (he : |x - g ^ 2 * y| ≤ ε * (1 + t)) :
      |x| ≤ B := by
    have ht' : 1 + t ≤ (1 + C) * M ^ 6 := by
      have h := mul_le_mul_of_nonneg_left hpow hC
      nlinarith only [htm, h, h₆]
    rw [show x = (x - g ^ 2 * y) + g ^ 2 * y by ring]
    have hy' : |g ^ 2 * y| ≤ g ^ 2 * (C * M ^ 6) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add he hy').trans ?_)
    have hh := mul_le_mul hsmall ht' (by linarith) (by positivity)
    exact (add_le_add hh le_rfl).trans_eq (by dsimp [B]; ring)
  exact ⟨H _ _ _ (integral_nonneg fun z => abs_nonneg _) hfm hcov.1 herr.1,
    H _ _ _ (integral_nonneg fun z => abs_nonneg _) hdfm hcov.2.1 herr.2.1,
    H _ _ _ (integral_nonneg fun z => abs_nonneg _) hfm hcov.2.2 herr.2.2⟩

end SigmaModel.SpinSource
