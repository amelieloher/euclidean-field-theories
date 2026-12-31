module

public import SigmaModel.Proofs.Cal.PosteriorStep.General
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# General lemmas for `CalTestsLimit` (P2:L5174–5190)

Lemmas without the hypotheses of `CalTestsLimit`: growth and local Lipschitz bounds for a polynomial,
the comparison of the means of a function which is nearly determined by a map, and the decay of a
power against an exponential.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel.CalTestsLimit

/-- A polynomial in finitely many variables grows like a power of the size of its arguments, and
so does its Lipschitz constant. -/
theorem exists_eval_bounds {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℝ) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ B : ℝ, 1 ≤ B → ∀ g g' : σ → ℝ, (∀ i, |g i| ≤ B) →
      (∀ i, |g' i| ≤ B) → |MvPolynomial.eval g f| ≤ C * B ^ d ∧
        |MvPolynomial.eval g f - MvPolynomial.eval g' f| ≤
          C * B ^ d * ∑ i, |g i - g' i| := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a|, 0, abs_nonneg a, fun B _ g g' _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, pow_zero, mul_one, le_refl, sub_self, abs_zero, true_and]
    exact mul_nonneg (abs_nonneg a) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  | add p q hp hq =>
    obtain ⟨C₁, d₁, hC₁, h₁⟩ := hp
    obtain ⟨C₂, d₂, hC₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, max d₁ d₂, add_nonneg hC₁ hC₂, fun B hB g g' hg hg' => ?_⟩
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have e₁ : C₁ * B ^ d₁ ≤ C₁ * B ^ max d₁ d₂ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_left _ _)) hC₁
    have e₂ : C₂ * B ^ d₂ ≤ C₂ * B ^ max d₁ d₂ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_right _ _)) hC₂
    have hS : 0 ≤ ∑ i, |g i - g' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨a1, a2⟩ := h₁ B hB g g' hg hg'
    obtain ⟨b1, b2⟩ := h₂ B hB g g' hg hg'
    simp only [map_add, add_mul]
    refine ⟨(abs_add_le _ _).trans (add_le_add (a1.trans e₁) (b1.trans e₂)), ?_⟩
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add
      (a2.trans (mul_le_mul_of_nonneg_right e₁ hS))
      (b2.trans (mul_le_mul_of_nonneg_right e₂ hS)))
  | mul_X p j hp =>
    obtain ⟨C, d, hC, h⟩ := hp
    refine ⟨2 * C, d + 1, by positivity, fun B hB g g' hg hg' => ?_⟩
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    obtain ⟨a1, a2⟩ := h B hB g g' hg hg'
    obtain ⟨a1', -⟩ := h B hB g' g hg' hg
    have hS : 0 ≤ ∑ i, |g i - g' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hj : |g j - g' j| ≤ ∑ i, |g i - g' i| :=
      Finset.single_le_sum (f := fun i => |g i - g' i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have hCB : 0 ≤ C * B ^ d := mul_nonneg hC (pow_nonneg hB0 d)
    have hone : C * B ^ d ≤ C * B ^ d * B := le_mul_of_one_le_right hCB hB
    simp only [map_mul, MvPolynomial.eval_X]
    constructor
    · rw [abs_mul, pow_succ]
      refine (mul_le_mul a1 (hg j) (abs_nonneg _) hCB).trans ?_
      nlinarith [mul_nonneg hCB hB0]
    · have hsplit : MvPolynomial.eval g p * g j - MvPolynomial.eval g' p * g' j =
          (MvPolynomial.eval g p - MvPolynomial.eval g' p) * g j +
            MvPolynomial.eval g' p * (g j - g' j) := by ring
      rw [hsplit, pow_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul a2 (hg j) (abs_nonneg _) (mul_nonneg hCB hS)
      have t2 := mul_le_mul a1' hj (abs_nonneg _) hCB
      have t3 := mul_le_mul_of_nonneg_right hone hS
      nlinarith [t1, t2, t3]

/-- Means of one function under two laws, when the function is bounded on a set carrying both laws
and nearly constant on the fibres of `π` within that set. -/
theorem abs_integral_sub_le_of_nearly_local {Q U : Type*} [MeasurableSpace Q]
    [StandardBorelSpace Q] [Nonempty Q] [MeasurableSpace U] [MeasurableEq U]
    (μ ν : Measure Q) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (π : Q → U)
    (hπ : Measurable π) (F : Q → ℝ) (hF : Measurable F) {S : Set Q} (hSm : MeasurableSet S)
    (hμ : ∀ᵐ q ∂μ, q ∈ S) (hν : ∀ᵐ q ∂ν, q ∈ S) {B η : ℝ} (hB : 0 < B) (hη : 0 ≤ η)
    (hbd : ∀ q ∈ S, |F q| ≤ B)
    (hloc : ∀ q ∈ S, ∀ q' ∈ S, π q = π q' → |F q - F q'| ≤ η) :
    |(∫ q, F q ∂μ) - ∫ q, F q ∂ν| ≤ η + 2 * B * (Bg.tv (μ.map π) (ν.map π)).toReal := by
  set G : Q → ℝ := fun q => max (-1) (min 1 (F q / B)) with hG
  have hGm : Measurable G := measurable_const.max (measurable_const.min (hF.div_const B))
  have hG1 : ∀ q, |G q| ≤ 1 := fun q =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hGS : ∀ q ∈ S, G q = F q / B := fun q hq => by
    have h := abs_le.1 (hbd q hq)
    have h1 : F q / B ≤ 1 := (div_le_one hB).2 h.2
    have h2 : -1 ≤ F q / B := by
      rw [le_div_iff₀ hB]
      linarith [h.1]
    simp only [hG, min_eq_right h1, max_eq_right h2]
  have key := CalPosteriorStep.abs_integral_sub_le_of_fibres μ ν π hπ G G hGm hGm hG1 hG1
    hSm hSm hμ hν (ε := η / B) (div_nonneg hη hB.le) (fun q hq q' hq' h => by
      rw [hGS q hq, hGS q' hq', div_sub_div_same, abs_div, abs_of_pos hB]
      exact div_le_div_of_nonneg_right (hloc q hq q' hq' h) hB.le)
  have hint : ∀ (ρ : Measure Q), (∀ᵐ q ∂ρ, q ∈ S) → ∫ q, G q ∂ρ = (∫ q, F q ∂ρ) / B := by
    intro ρ hρ
    rw [← integral_div]
    exact integral_congr_ae (hρ.mono fun q hq => hGS q hq)
  rw [hint μ hμ, hint ν hν, div_sub_div_same, abs_div, abs_of_pos hB, div_le_iff₀ hB] at key
  refine key.trans (le_of_eq ?_)
  field_simp

/-- A power times a decaying exponential is eventually small. -/
theorem eventually_pow_mul_exp_le (K : ℝ) (N : ℕ) {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, K * (k : ℝ) ^ N * Real.exp (-c * k) ≤ ε := by
  have h : Tendsto (fun x : ℝ => x ^ (N : ℝ) * Real.exp (-c * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ c hc
  have h' : Tendsto (fun k : ℕ => K * ((k : ℝ) ^ N * Real.exp (-c * k))) atTop (𝓝 (K * 0)) := by
    refine (Tendsto.const_mul K (h.comp tendsto_natCast_atTop_atTop)).congr fun k => ?_
    simp only [Function.comp_apply, Real.rpow_natCast]
  rw [mul_zero] at h'
  filter_upwards [h'.eventually_le_const hε] with k hk
  rwa [mul_assoc]

/-- A multiple of the squared logarithm of an affine function is eventually below the argument. -/
theorem eventually_log_sq_le (A a b : ℝ) (hb : 0 < b) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, A * Real.log (a + b * k) ^ 2 + J ≤ k := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ 2 / (b⁻¹ * x + (-a / b))) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop b⁻¹ (-a / b) 2 (inv_ne_zero hb.ne')
  have haff : Tendsto (fun k : ℕ => a + b * (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop)
  have h' : Tendsto (fun k : ℕ => A * (Real.log (a + b * k) ^ 2 / k)) atTop (𝓝 (A * 0)) := by
    refine Tendsto.const_mul A ((h.comp haff).congr fun k => ?_)
    have e : b⁻¹ * (a + b * (k : ℝ)) + -a / b = k := by
      field_simp
      ring
    simp only [Function.comp_apply, e]
  rw [mul_zero] at h'
  filter_upwards [h'.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_ge_atTop (2 * J + 1)] with k hk hJ
  have hk0 : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k by omega)
  have hJ' : 2 * (J : ℝ) + 1 ≤ k := by exact_mod_cast hJ
  rw [← mul_div_assoc, div_le_iff₀ hk0] at hk
  linarith

end SigmaModel.CalTestsLimit
