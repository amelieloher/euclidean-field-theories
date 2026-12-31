module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Polynomials, helper: moments of the coordinates of a Gaussian vector

For `x ~ multivariateGaussian 0 S` with `S ⪰ 0` the coordinate `x_i` has the law `N(0, S_ii)`, so
`E|x_i|^r = S_ii^{r/2} E|y|^r` with `y ~ N(0,1)`. With Hölder's inequality for finitely many factors and
Minkowski's inequality: `E Π_{k<m} (a_k + |x_{i_k}|)^q ≤ Π_k (a_k + σ g(qm))^q` whenever `S_{i_k i_k} ≤ σ²`, with
`g(r) = (E|y|^r)^{1/r}`. These bound the Gaussian moments of polynomials at `JB + Z`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Polynomials

/-- `g(r) = (E|y|^r)^{1/r}` for the standard real Gaussian `y`. -/
def gK (r : ℝ) : ℝ≥0∞ := (∫⁻ y, ‖y‖ₑ ^ r ∂(gaussianReal 0 1)) ^ (1 / r)

theorem gK_lt_top {r : ℝ} (hr : 0 < r) : gK r < ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (Real.toNNReal r)).eLpNorm_lt_top
  have hr' : ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simp [hr]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr' ENNReal.coe_ne_top] at h
  simpa [gK, Real.coe_toNNReal _ hr.le, hr.le] using h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

/-- `E|x_i|^r = (S_ii)^{r/2} E|y|^r`. -/
theorem lintegral_coord_rpow (hS : S.PosSemidef) (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x, ‖x i‖ₑ ^ r ∂(multivariateGaussian 0 S) =
      ENNReal.ofReal (Real.sqrt (S i i)) ^ r * ∫⁻ y, ‖y‖ₑ ^ r ∂(gaussianReal 0 1) := by
  have hm : Measurable fun y : ℝ => ‖y‖ₑ ^ r := measurable_enorm.pow_const r
  rw [(measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).lintegral_comp hm]
  have hs : 0 ≤ S i i := hS.diag_nonneg
  have hg : gaussianReal ((0 : EuclideanSpace ℝ ι) i) (S i i).toNNReal =
      (gaussianReal 0 1).map (fun y => Real.sqrt (S i i) * y) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hs, Real.coe_toNNReal _ hs]
  rw [hg, lintegral_map hm (measurable_const_mul _)]
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr]
  rw [lintegral_const_mul _ hm, Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]

/-- Minkowski for one factor: `(E(a + |x_i|)^r)^{1/r} ≤ a + σ g(r)` if `S_ii ≤ σ²`, `r ≥ 1`. -/
theorem lintegral_add_coord_rpow_le (hS : S.PosSemidef) (i : ι) {r : ℝ} (hr : 1 ≤ r) (a : ℝ≥0∞)
    {σ : ℝ} (hσ : Real.sqrt (S i i) ≤ σ) :
    (∫⁻ x, (a + ‖x i‖ₑ) ^ r ∂(multivariateGaussian 0 S)) ^ (1 / r) ≤ a + ENNReal.ofReal σ * gK r := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have h := ENNReal.lintegral_Lp_add_le (μ := multivariateGaussian 0 S) (f := fun _ => a)
    (g := fun x => ‖x i‖ₑ) aemeasurable_const (Measurable.aemeasurable (by fun_prop)) hr
  refine h.trans (add_le_add ?_ ?_)
  · simp only [lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  · rw [lintegral_coord_rpow hS i hr0.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hσ) _

/-- **Moments of products**: `E Π_{k<m} (a_k + |x_{i_k}|)^q ≤ Π_k (a_k + σ g(qm))^q` for `q ≥ 1`. -/
theorem lintegral_prod_le (hS : S.PosSemidef) {m : ℕ} (l : Fin m → ι) (a : Fin m → ℝ≥0∞) {q : ℝ}
    (hq : 1 ≤ q) {σ : ℝ} (hσ : ∀ k, Real.sqrt (S (l k) (l k)) ≤ σ) :
    ∫⁻ x, ∏ k, (a k + ‖x (l k)‖ₑ) ^ q ∂(multivariateGaussian 0 S) ≤
      ∏ k, (a k + ENNReal.ofReal σ * gK (q * m)) ^ q := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hqm : 1 ≤ q * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hH := ENNReal.lintegral_prod_norm_pow_le (μ := multivariateGaussian 0 S) Finset.univ
    (f := fun k x => (a k + ‖x (l k)‖ₑ) ^ (q * m))
    (fun k _ => Measurable.aemeasurable (by fun_prop))
    (p := fun _ => 1 / (m : ℝ)) (by simp [Finset.card_univ]; field_simp) (fun _ _ => by positivity)
  have e1 : ∀ (k : Fin m) (x : EuclideanSpace ℝ ι),
      ((a k + ‖x (l k)‖ₑ) ^ (q * m)) ^ (1 / (m : ℝ)) = (a k + ‖x (l k)‖ₑ) ^ q := fun k x => by
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  simp only [e1] at hH
  refine hH.trans (Finset.prod_le_prod' fun k _ => ?_)
  have h1 := lintegral_add_coord_rpow_le hS (l k) hqm (a k) (hσ k)
  calc (∫⁻ x, (a k + ‖x (l k)‖ₑ) ^ (q * m) ∂(multivariateGaussian 0 S)) ^ (1 / (m : ℝ))
      = ((∫⁻ x, (a k + ‖x (l k)‖ₑ) ^ (q * m) ∂(multivariateGaussian 0 S)) ^ (1 / (q * m))) ^ q := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ (a k + ENNReal.ofReal σ * gK (q * m)) ^ q := ENNReal.rpow_le_rpow h1 hq0.le

end YMFlow.M2.Proofs.Polynomials
