module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import KPZ.Proofs.Foundations.Gaussian.GaussianTail
import Mathlib.Analysis.Real.Pi.Bounds

/-! The numerical tail comparisons of Lemma 9.14. -/

open Filter ProbabilityTheory

namespace KPZ.Attempt

private theorem eventually_log_le (r : ℝ) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ r * L := by
  filter_upwards [Real.isLittleO_log_id_atTop.def hr, eventually_ge_atTop (0 : ℝ)] with L h hL
  simpa only [Real.norm_eq_abs, abs_of_nonneg hL, id_eq] using (le_abs_self (Real.log L)).trans h

/-- The entropy bound retains the margin between the two exponents in the proof of
Lemma 9.14. -/
public theorem entropy_tail_numeric (C : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (-(0.551 * L)) ≤
        Real.exp (-((0.55 * L + C - Real.log (1 - (1 - 1 / L))) / (1 - 1 / L))) -
          Real.exp (-L) := by
  let T : ℝ := max 2 (max ((C + 1) / 0.00025) (Real.log 2 / 0.0005))
  filter_upwards [eventually_log_le 0.00025 (by norm_num), eventually_ge_atTop T] with L hl hL
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := by linarith
  have hCA : (C + 1) / 0.00025 ≤ L := (le_max_of_le_right (le_max_left _ _)).trans hL
  have hlog₂ : Real.log 2 / 0.0005 ≤ L := (le_max_of_le_right (le_max_right _ _)).trans hL
  have hlam : 0 < 1 - 1 / L := by rw [sub_pos, div_lt_one hL₀]; linarith
  have hu : (0.55 * L + C - Real.log (1 - (1 - 1 / L))) / (1 - 1 / L) ≤ 0.5505 * L := by
    rw [div_le_iff₀ hlam, show 1 - (1 - 1 / L) = L⁻¹ by ring, Real.log_inv]
    have he : 0.5505 * L * (1 - 1 / L) = 0.5505 * L - 0.5505 := by
      field_simp
    rw [he]
    linarith only [hl, (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.00025)).mp hCA]
  have h₂ : 2 * Real.exp (-(0.551 * L)) ≤ Real.exp (-(0.5505 * L)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
    linarith only [(div_le_iff₀ (by norm_num : (0 : ℝ) < 0.0005)).mp hlog₂]
  have h₃ : Real.exp (-L) ≤ Real.exp (-(0.551 * L)) := Real.exp_le_exp.mpr (by linarith)
  linarith only [h₂, h₃, Real.exp_le_exp.mpr (neg_le_neg hu)]

/-- The Gaussian comparison at (u=sqrt{2cdot0.551 L}). -/
public theorem gaussian_tail_numeric :
    ∀ᶠ L : ℝ in atTop,
      1 - Real.exp (-(0.551 * L)) ≤ cdf (gaussianReal 0 1) (Real.sqrt (2 * 0.551 * L)) ∧
      2 * Real.exp (-(0.88 * L)) ≤
        1 - cdf (gaussianReal 0 1) (1.26 * Real.sqrt (2 * 0.551 * L)) := by
  let T : ℝ := max 1 (Real.log 24 / 0.002)
  filter_upwards [eventually_log_le 0.002 (by norm_num), eventually_ge_atTop T] with L hl hL
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 ≤ L := by linarith
  let u := Real.sqrt (2 * 0.551 * L)
  let w := 1.26 * u
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hu : u ^ 2 = 2 * 0.551 * L := Real.sq_sqrt (by positivity)
  have hw : w ^ 2 = 1.26 ^ 2 * (2 * 0.551 * L) := by
    dsimp only [w]
    rw [mul_pow, hu]
  have hw₀ : 0 ≤ w := by dsimp only [w]; positivity
  have hw₁ : 1 ≤ w := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt hw₀ (by decide : 2 ≠ 0)
    nlinarith only [hw, hL₁, this]
  have hwL : w ≤ 2 * L := by
    nlinarith only [hw, hL₁, mul_nonneg hL₀ (sub_nonneg.mpr hL₁), sq_nonneg (w - 2 * L)]
  refine ⟨?_, ?_⟩
  · have hh := (Foundations.gaussianTail.2.1 u hu₀).1
    rw [hu, show -(2 * 0.551 * L) / 2 = -(0.551 * L) by ring] at hh
    change 1 - Real.exp (-(0.551 * L)) ≤ cdf (gaussianReal 0 1) u
    linarith only [hh, Real.exp_pos (-(0.551 * L))]
  · have hlo := (Foundations.gaussianTail.1 w (by linarith)).1
    rw [gaussianPDFReal_def] at hlo
    simp only [NNReal.coe_one, mul_one, sub_zero] at hlo
    have hπ₀ : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hπ : Real.sqrt (2 * Real.pi) ≤ 3 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hfactor : 1 / (12 * L) ≤ w / (1 + w ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hh : 1 + w ^ 2 ≤ 2 * w ^ 2 := by nlinarith only [hw₁, sq_nonneg (w - 1)]
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * ((1 + w ^ 2) * Real.sqrt (2 * Real.pi))
        _ ≤ 1 * ((2 * w ^ 2) * 3) := by gcongr
        _ ≤ w * (12 * L) := by
          have := mul_le_mul_of_nonneg_left hwL hw₀
          nlinarith only [this]
    have hdecay : 2 * Real.exp (-(0.88 * L)) ≤ (1 / (12 * L)) * Real.exp (-w ^ 2 / 2) := by
      have hlog₂₄ : Real.log 24 ≤ 0.002 * L :=
        by simpa only [mul_comm L] using
          (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.002)).mp ((le_max_right _ _).trans hL)
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 12 * L)]
      have he : 2 * Real.exp (-(0.88 * L)) * (12 * L) =
          Real.exp (Real.log 24 + Real.log L + -(0.88 * L)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
        ring
      rw [he, Real.exp_le_exp, hw]
      linarith only [hl, hlog₂₄, hL₀]
    exact hdecay.trans ((mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le).trans (by
      rwa [mul_assoc]))

/-- The Markov loss from the sampled-path bound is smaller than the target probability. -/
public theorem sampled_tail_numeric {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      2 * (C * Real.exp (-(c * L ^ 2))) ≤ Real.exp (-(0.88 * L)) := by
  let T : ℝ := max 1 ((0.88 + max 0 (Real.log (2 * C))) / c)
  filter_upwards [eventually_ge_atTop T] with L hL
  have h₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hh := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hL)
  have hk : Real.log (2 * C) ≤ max 0 (Real.log (2 * C)) * L :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) h₁)
  rw [← mul_assoc, ← Real.exp_log (show 0 < 2 * C by positivity), ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [hk, mul_le_mul_of_nonneg_right hh (show 0 ≤ L by linarith)]

end KPZ.Attempt
