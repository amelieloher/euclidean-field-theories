module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Mathlib.Probability.Moments.Tilted

/-! The variance bound for the exponential tilts implies the estimate at paper line 1273. -/

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

private theorem mgf_bound_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {C s : ℝ}
    (hi : ∀ t : ℝ, Integrable (fun x => Real.exp (t * F x)) μ)
    (hmean : ∫ x, F x ∂μ = 0)
    (hvar : ∀ t : ℝ, variance F (μ.tilted fun x => t * F x) ≤ C)
    (hs : 0 < s) : mgf F μ s ≤ Real.exp (C * s ^ 2 / 2) := by
  have hall : interior (integrableExpSet F μ) = Set.univ := by
    have : integrableExpSet F μ = Set.univ := Set.eq_univ_of_forall hi
    rw [this, interior_univ]
  obtain ⟨u, _, hu⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul hs hmean (by rw [hall]; exact Set.subset_univ _)
  rw [← exp_cgf (hi s), Real.exp_le_exp, hu,
    ← variance_tilted_mul (show u ∈ interior (integrableExpSet F μ) by rw [hall]; trivial)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hvar u) (sq_nonneg s)) (by norm_num)

public theorem subGaussianOfTiltedVariance : SubGaussian.ofTiltedVariance.Stmt := by
  intro Ω _ μ _ F C hF hi hmean hvar s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hi' (t : ℝ) : Integrable (fun x => Real.exp (t * (-F x))) μ := by
      simpa only [mul_neg, neg_mul] using hi (-t)
    have hmean' : ∫ x, -F x ∂μ = 0 := by rw [integral_neg, hmean, neg_zero]
    have hvar' (t : ℝ) : variance (fun x => -F x) (μ.tilted fun x => t * (-F x)) ≤ C := by
      simpa only [variance_fun_neg, mul_neg, neg_mul] using hvar (-t)
    simpa only [mgf, mul_neg, neg_mul, neg_neg, neg_sq] using
      mgf_bound_of_pos hi' hmean' hvar' (neg_pos.mpr hs)
  · simp
  · exact mgf_bound_of_pos hi hmean hvar hs

end Phi44.Proofs
