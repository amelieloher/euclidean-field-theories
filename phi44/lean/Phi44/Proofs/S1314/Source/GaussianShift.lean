module

public import Phi44.Statements.S1314.Source
public import Mathlib.Probability.Moments.SubGaussian
import Phi44.Proofs.S1314.Source.ShiftEnergy

/-! Gaussian domination for the spin increments in Lemma 13.4,
paper line 4611. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal

namespace Phi44.Proofs.Source

/-- Gaussian domination applied at every scalar multiple of the finite
difference of a row, with the variance parameter supplied by its energy. -/
public theorem axialDifference_subGaussian (hDom : TorusGaussianDomination.Stmt) {N : ℕ} [NeZero N]
    (he : Even N) (hN : 4 ≤ N) {mass g : ℝ} (hg : 0 < g) (r : TorusField N)
    (k : Fin 4) (m : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) {c : ℝ≥0}
    (hc : ((m : ℝ) / ℓ) ^ 2 * ∑ x, r x ^ 2 ≤ c) :
    let f : TorusField N := fun x => (r (x - m • unitSite k) - r x) / ℓ
    HasSubgaussianMGF (fun φ => f ⬝ᵥ φ) c (torusGibbs N mass g) := by
  intro f
  obtain ⟨w, hw⟩ := axialDifference_laplacian_solvable r k m ℓ hℓ
  obtain ⟨hSum, hEnergy⟩ := axialDifference_inverseLaplacian r w k m ℓ hℓ
  have hw' : (-laplacian N) *ᵥ w = f := hw
  have hEnergy' := (hEnergy hw).trans hc
  constructor
  · intro t
    have ht : ∑ x, (t • f) x = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, show ∑ x, f x = 0 from hSum, mul_zero]
    have htw : (-laplacian N) *ᵥ (t • w) = t • f := by rw [Matrix.mulVec_smul, hw']
    simpa only [smul_dotProduct, smul_eq_mul] using (hDom g hg N he hN mass (t • f) (t • w) ht htw).1
  · intro t
    have ht : ∑ x, (t • f) x = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, show ∑ x, f x = 0 from hSum, mul_zero]
    have htw : (-laplacian N) *ᵥ (t • w) = t • f := by rw [Matrix.mulVec_smul, hw']
    calc
      _ ≤ Real.exp (((t • f) ⬝ᵥ (t • w)) / 2) := by
        simpa only [mgf, smul_dotProduct, smul_eq_mul] using (hDom g hg N he hN mass (t • f) (t • w) ht htw).2
      _ ≤ _ := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          show t * (t * (f ⬝ᵥ w)) = (f ⬝ᵥ w) * t ^ 2 by ring]
        gcongr

/-- All exponential moments of the absolute value are genuine integrals. -/
public theorem subGaussian_integrable_exp_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (t : ℝ) :
    Integrable (fun x => Real.exp (t * |X x|)) μ := by
  have hPlus := h.integrable_exp_mul t
  have hMinus := h.integrable_exp_mul (-t)
  have hM := h.aemeasurable
  refine (hPlus.add hMinus).mono' (show AEStronglyMeasurable (fun x => Real.exp (t * |X x|)) μ
    from (show AEMeasurable (fun x => Real.exp (t * |X x|)) μ by fun_prop).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 (X x) with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- An eighth moment bound with the full eighth power of the
subgaussian scale. -/
public theorem subGaussian_eighth_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {σ : ℝ} (hσ : 0 < σ)
    (hc : (c : ℝ) ≤ σ ^ 2) :
    ∫ x, |X x| ^ 8 ∂μ ≤ (80640 * Real.exp (1 / 2)) * σ ^ 8 := by
  have hPlus := h.integrable_exp_mul σ⁻¹
  have hMinus := h.integrable_exp_mul (-σ⁻¹)
  have he (x : Ω) : |X x| ^ 8 ≤ (40320 * σ ^ 8) * Real.exp (σ⁻¹ * |X x|) := by
    have ht : 0 ≤ σ⁻¹ * |X x| := by positivity
    have hh := Real.pow_div_factorial_le_exp _ ht 8
    rw [mul_pow, inv_pow, inv_mul_eq_div, div_div] at hh
    norm_num at hh
    apply (div_le_iff₀ (by positivity : 0 < σ ^ 8 * 40320)).mp at hh
    rwa [mul_comm (σ ^ 8), mul_comm (Real.exp _)] at hh
  have he' (x : Ω) : |X x| ^ 8 ≤
      (40320 * σ ^ 8) * (Real.exp (σ⁻¹ * X x) + Real.exp (-σ⁻¹ * X x)) := by
    refine (he x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_total 0 (X x) with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hInt : Integrable (fun x => |X x| ^ 8) μ := by
    have hM := h.aemeasurable
    refine ((hPlus.add hMinus).const_mul (40320 * σ ^ 8)).mono'
      (show AEStronglyMeasurable (fun x => |X x| ^ 8) μ
        from (show AEMeasurable (fun x => |X x| ^ 8) μ by fun_prop).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs, abs_pow, abs_abs, Pi.add_apply] using he' x
  have hmgf (t : ℝ) (ht : t ^ 2 = (σ ^ 2)⁻¹) : mgf X μ t ≤ Real.exp (1 / 2) := by
    refine (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
    rw [ht, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hσ)).2 (by simpa using hc)) (by norm_num)
  calc
    _ ≤ ∫ x, (40320 * σ ^ 8) * (Real.exp (σ⁻¹ * X x) + Real.exp (-σ⁻¹ * X x)) ∂μ :=
      integral_mono hInt ((hPlus.add hMinus).const_mul _) he'
    _ = (40320 * σ ^ 8) * (mgf X μ σ⁻¹ + mgf X μ (-σ⁻¹)) := by
      rw [integral_const_mul, integral_add hPlus hMinus]
      rfl
    _ ≤ (40320 * σ ^ 8) * (Real.exp (1 / 2) + Real.exp (1 / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hmgf _ (inv_pow ..)) (hmgf _ (by rw [neg_sq, inv_pow]))) (by positivity)
    _ = _ := by ring

end Phi44.Proofs.Source
