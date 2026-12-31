module

public import Phi44.Defs.S1011.Chains
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! # Fourth cumulants under addition of independent Gaussian noise

This is the cancellation used at line 3775. The second and fourth moments
are expanded under the product law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44.Proofs

private theorem centered_gaussian_moments (v : ℝ≥0) :
    (∫ t, t ∂gaussianReal 0 v) = 0 ∧
    (∫ t, t ^ 2 ∂gaussianReal 0 v) = (v : ℝ) ∧
    (∫ t, t ^ 3 ∂gaussianReal 0 v) = 0 ∧
    (∫ t, t ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  let a : ℝ := v
  let E := fun t : ℝ => Real.exp (a * t ^ 2 / 2)
  have he (t : ℝ) : HasDerivAt E (a * t * E t) t := by
    have h := ((((hasDerivAt_id t).pow 2).const_mul a).div_const 2).exp
    change HasDerivAt E _ t at h
    convert h using 1
    change a * t * E t = E t * (a * (↑(2 : ℕ) * t ^ (2 - 1) * 1) / 2)
    norm_num
    ring
  have hd1 : deriv E = fun t => (a * t) * E t := funext fun t => (he t).deriv
  have hd2 : deriv (fun t => (a * t) * E t) = fun t => (a + a ^ 2 * t ^ 2) * E t := by
    ext t
    convert (((hasDerivAt_id t).const_mul a).mul (he t)).deriv using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have hd3 : deriv (fun t => (a + a ^ 2 * t ^ 2) * E t) =
      fun t => (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * E t := by
    ext t
    convert (((((hasDerivAt_id t).pow 2).const_mul (a ^ 2)).const_add a).mul (he t)).deriv using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq, mul_one]
      norm_num
      ring
  have hd4 : deriv (fun t => (3 * a ^ 2 * t + a ^ 3 * t ^ 3) * E t) =
      fun t => (3 * a ^ 2 + 6 * a ^ 3 * t ^ 2 + a ^ 4 * t ^ 4) * E t := by
    ext t
    convert (((((hasDerivAt_id t).const_mul (3 * a ^ 2)).add
      (((hasDerivAt_id t).pow 3).const_mul (a ^ 3))).mul (he t)).deriv) using 1
    · rfl
    · simp only [Pi.add_apply, Pi.pow_apply, id_eq, mul_one]
      norm_num
      ring
  have hm (n : ℕ) : (∫ t, t ^ n ∂gaussianReal 0 v) = iteratedDeriv n E 0 := by
    have h := iteratedDeriv_mgf_zero (X := fun t : ℝ => t) (μ := gaussianReal 0 v) (by simp) n
    simpa only [mgf_fun_id_gaussianReal, Pi.pow_apply, zero_mul, zero_add, E, a] using h.symm
  refine ⟨integral_id_gaussianReal, ?_, ?_, ?_⟩
  · rw [hm, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
    simp [E, a]
  · rw [hm, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]
    simp [E]
  · rw [hm, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hd1, hd2, hd3, hd4]
    simp [E, a]

private theorem integrable_powers {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (h : MemLp U 4 μ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun ω => U ω ^ k) μ := by
  have h' : MemLp U (k : ℝ≥0∞) μ := h.mono_exponent (by exact_mod_cast hk)
  exact (integrable_norm_iff (h.aestronglyMeasurable.pow k)).mp
    (by simpa only [Pi.pow_apply, norm_pow] using h'.integrable_norm_pow')

private theorem integral_add_fun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

/-- Adding an independent centered real Gaussian preserves the fourth cumulant. -/
public theorem cum4_prod_add_gaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (hU : MemLp U 4 μ) (v : ℝ≥0) :
    cum4 (μ.prod (gaussianReal 0 v)) (fun p => U p.1 + p.2) = cum4 μ U := by
  let γ := gaussianReal 0 v
  let a : ℝ := v
  have h₁ (n : ℕ) (hn : n ≤ 4) := integrable_powers hU hn
  have h₂ (n : ℕ) : Integrable (fun x : ℝ => x ^ n) γ :=
    (integrable_norm_iff (by fun_prop)).mp (by
      simpa only [norm_pow, id_eq] using (memLp_id_gaussianReal (μ := 0) (v := v) (n : ℝ≥0)).integrable_norm_pow')
  have hp (n j : ℕ) (hn : n ≤ 4) :
      Integrable (fun p : Ω × ℝ => U p.1 ^ n * p.2 ^ j) (μ.prod γ) :=
    (h₁ n hn).mul_prod (h₂ j)
  have hm (n j : ℕ) :
      (∫ p : Ω × ℝ, U p.1 ^ n * p.2 ^ j ∂μ.prod γ) =
        (∫ x, U x ^ n ∂μ) * (∫ y, y ^ j ∂γ) :=
    integral_prod_mul (fun x => U x ^ n) (fun y => y ^ j)
  obtain ⟨hg1, hg2, hg3, hg4⟩ := centered_gaussian_moments v
  change (∫ t, t ∂γ) = 0 at hg1
  change (∫ t, t ^ 2 ∂γ) = a at hg2
  change (∫ t, t ^ 3 ∂γ) = 0 at hg3
  change (∫ t, t ^ 4 ∂γ) = 3 * a ^ 2 at hg4
  have hsq :
      (∫ p : Ω × ℝ, (U p.1 + p.2) ^ 2 ∂μ.prod γ) = (∫ x, U x ^ 2 ∂μ) + a := by
    simp_rw [show ∀ x y : ℝ, (x + y) ^ 2 = x ^ 2 * y ^ 0 +
      2 * (x ^ 1 * y ^ 1) + x ^ 0 * y ^ 2 by intros; ring]
    have hs := integral_add_fun ((hp 2 0 (by decide)).add ((hp 1 1 (by decide)).const_mul 2))
      (hp 0 2 (by decide))
    simp only [Pi.add_apply] at hs
    rw [hs, integral_add_fun (hp 2 0 (by decide)) ((hp 1 1 (by decide)).const_mul 2),
      integral_const_mul, hm, hm, hm]
    simp [hg1, hg2]
  have hfour :
      (∫ p : Ω × ℝ, (U p.1 + p.2) ^ 4 ∂μ.prod γ) =
        (∫ x, U x ^ 4 ∂μ) + 6 * (∫ x, U x ^ 2 ∂μ) * a + 3 * a ^ 2 := by
    simp_rw [show ∀ x y : ℝ, (x + y) ^ 4 = x ^ 4 * y ^ 0 + 4 * (x ^ 3 * y ^ 1) +
      6 * (x ^ 2 * y ^ 2) + 4 * (x ^ 1 * y ^ 3) + x ^ 0 * y ^ 4 by intros; ring]
    have h40 := hp 4 0 (by decide)
    have h31 := (hp 3 1 (by decide)).const_mul 4
    have h22 := (hp 2 2 (by decide)).const_mul 6
    have h13 := (hp 1 3 (by decide)).const_mul 4
    have h04 := hp 0 4 (by decide)
    have ha := integral_add_fun (((h40.add h31).add h22).add h13) h04
    have hb := integral_add_fun ((h40.add h31).add h22) h13
    have hc := integral_add_fun (h40.add h31) h22
    simp only [Pi.add_apply] at ha hb hc
    rw [ha, hb, hc, integral_add_fun h40 h31]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      hm 4 0, hm 3 1, hm 2 2, hm 1 3, hm 0 4]
    simp only [pow_zero, pow_one, integral_const, probReal_univ,
      one_smul, hg1, hg2, hg3, hg4, mul_one, mul_zero, add_zero, one_mul]
    ring
  rw [cum4, cum4, hsq, hfour]
  ring

end Phi44.Proofs
