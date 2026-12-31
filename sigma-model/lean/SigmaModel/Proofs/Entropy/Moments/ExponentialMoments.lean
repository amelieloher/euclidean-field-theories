module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # One-sided exponential integrability from even moments, P2:L5424. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.EntropyMoments

/-- Equality of integrable even powers transfers an exponential absolute moment. -/
theorem exponential_of_even_moments {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {f : X → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (hν : Integrable (fun x => Real.exp (c * |f x|)) ν)
    (hi : ∀ k : ℕ, Integrable (fun x => f x ^ (2 * k)) μ ∧
      Integrable (fun x => f x ^ (2 * k)) ν)
    (hm : ∀ k : ℕ, (∫ x, f x ^ (2 * k) ∂μ) = ∫ x, f x ^ (2 * k) ∂ν) :
    Integrable (fun x => Real.exp (c * |f x|)) μ := by
  let g (k : ℕ) (x : X) := (c * f x) ^ (2 * k) / ((2 * k).factorial : ℝ)
  have hg (k : ℕ) : Measurable (g k) := by dsimp [g]; fun_prop
  have hgn (k : ℕ) (x : X) : 0 ≤ g k x := by
    dsimp [g]
    rw [pow_mul']
    positivity
  have hgi (ρ : Measure X) (hρ : ∀ k : ℕ, Integrable (fun x => f x ^ (2 * k)) ρ)
      (k : ℕ) : Integrable (g k) ρ := by
    simpa only [g, mul_pow] using ((hρ k).const_mul (c ^ (2 * k))).div_const _
  have hge (k : ℕ) : (∫ x, g k x ∂μ) = ∫ x, g k x ∂ν := by
    simp only [g, mul_pow, integral_div, integral_const_mul, hm]
  have he (ρ : Measure X) :
      (∫⁻ x, ENNReal.ofReal (Real.cosh (c * f x)) ∂ρ) =
        ∑' k, ∫⁻ x, ENNReal.ofReal (g k x) ∂ρ := by
    have hs (x : X) : ENNReal.ofReal (Real.cosh (c * f x)) =
        ∑' k, ENNReal.ofReal (g k x) := by
      rw [← (Real.hasSum_cosh (c * f x)).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun k => hgn k x)
          (Real.hasSum_cosh (c * f x)).summable]
    simp_rw [hs]
    exact lintegral_tsum fun k => (hg k).ennreal_ofReal.aemeasurable
  have heq : (∫⁻ x, ENNReal.ofReal (Real.cosh (c * f x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (Real.cosh (c * f x)) ∂ν := by
    rw [he, he]
    congr 1
    funext k
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi μ (fun k => (hi k).1) k)
      (Eventually.of_forall (hgn k)),
      ← ofReal_integral_eq_lintegral_ofReal (hgi ν (fun k => (hi k).2) k)
      (Eventually.of_forall (hgn k)), hge]
  have hpos (r : ℝ) : 0 ≤ Real.cosh r := by rw [Real.cosh_eq]; positivity
  have hcoshν : Integrable (fun x => Real.cosh (c * f x)) ν := by
    refine hν.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos _), Real.cosh_eq]
    have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self (f x)) hc.le)
    have h₂ := Real.exp_le_exp.mpr (show -(c * f x) ≤ c * |f x| by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hc.le)
    linarith
  have hfin : (∫⁻ x, ENNReal.ofReal (Real.cosh (c * f x)) ∂μ) ≠ ∞ := by
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hcoshν
      (Eventually.of_forall fun _ => hpos _)]
    exact ENNReal.ofReal_ne_top
  have hcoshμ : Integrable (fun x => Real.cosh (c * f x)) μ := by
    have hh := integrable_toReal_of_lintegral_ne_top
      (show Measurable (fun x => ENNReal.ofReal (Real.cosh (c * f x))) by
        fun_prop).aemeasurable hfin
    simpa only [ENNReal.toReal_ofReal (hpos _)] using hh
  refine (hcoshμ.const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change Real.exp (c * |f x|) ≤ 2 * Real.cosh (c * f x)
  rw [← Real.cosh_abs (c * f x), abs_mul, abs_of_nonneg hc.le, Real.cosh_eq]
  linarith [Real.exp_pos (-(c * |f x|))]

/-- Exponential moments near zero are closed under finite linear combinations. -/
theorem exponential_finset_sum {X I : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (s : Finset I) (f : I → X → ℝ)
    (hf : ∀ i, Measurable (f i))
    (h : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ Integrable (fun x => Real.exp (c * |f i x|)) μ) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x => Real.exp (c * |∑ i ∈ s, f i x|)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by norm_num, by simp⟩
  | insert i s his ih =>
    obtain ⟨a, ha, hia⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hib⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    let c := min a b / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hc₁ : 2 * c ≤ a := by dsimp [c]; linarith [min_le_left a b]
    have hc₂ : 2 * c ≤ b := by dsimp [c]; linarith [min_le_right a b]
    refine ⟨c, hc, (hia.add hib).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Finset.sum_insert his]
    change Real.exp (c * |f i x + ∑ j ∈ s, f j x|) ≤
      Real.exp (a * |f i x|) + Real.exp (b * |∑ j ∈ s, f j x|)
    have htri := mul_le_mul_of_nonneg_left (abs_add_le (f i x) (∑ j ∈ s, f j x)) hc.le
    rcases le_total |f i x| |∑ j ∈ s, f j x| with hle | hle
    · have hbound : c * |f i x + ∑ j ∈ s, f j x| ≤ b * |∑ j ∈ s, f j x| := by
        nlinarith [mul_le_mul_of_nonneg_left hle hc.le,
          mul_le_mul_of_nonneg_right hc₂ (abs_nonneg (∑ j ∈ s, f j x))]
      exact (Real.exp_le_exp.mpr hbound).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · have hbound : c * |f i x + ∑ j ∈ s, f j x| ≤ a * |f i x| := by
        nlinarith [mul_le_mul_of_nonneg_left hle hc.le,
          mul_le_mul_of_nonneg_right hc₁ (abs_nonneg (f i x))]
      exact (Real.exp_le_exp.mpr hbound).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

end SigmaModel.EntropyMoments

