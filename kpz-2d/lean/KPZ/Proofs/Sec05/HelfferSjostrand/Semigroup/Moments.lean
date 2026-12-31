module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moment bounds for the differentiated expectation

Polynomial bounds on the test and its derivative give the integrability and convergence
needed for the initial-height derivative in (2.4).
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace KPZ.Foundations.SemigroupDerivative

variable {E Ω ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] {P : Measure Ω}

/-- The derivative growth bound also gives a polynomial bound on the test function. -/
public theorem test_growth {f : E → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ N)
    (x : E) : ‖f x‖ ≤ (‖f 0‖ + C) * (1 + ‖x‖) ^ (N + 1) := by
  let B := closedBall (0 : E) ‖x‖
  have h0 : (0 : E) ∈ B := by simp [B, Metric.mem_closedBall]
  have hx : x ∈ B := by simp [B, Metric.mem_closedBall, dist_zero_right]
  have hdiff : ‖f x - f 0‖ ≤ (C * (1 + ‖x‖) ^ N) * ‖x‖ := by
    simpa only [sub_zero] using
      (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hf y) (fun y hy => (hb y).trans (by
          change dist y 0 ≤ ‖x‖ at hy
          rw [dist_zero_right] at hy
          gcongr)) h0 hx
  have hp : (1 : ℝ) ≤ (1 + ‖x‖) ^ (N + 1) := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  calc
    ‖f x‖ ≤ ‖f x - f 0‖ + ‖f 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f x - f 0) (f 0)
    _ ≤ C * (1 + ‖x‖) ^ N * (1 + ‖x‖) + ‖f 0‖ * (1 + ‖x‖) ^ (N + 1) :=
      add_le_add (hdiff.trans (by gcongr; linarith)) (le_mul_of_one_le_right (norm_nonneg _) hp)
    _ = _ := by rw [pow_succ, add_mul]; ring

/-- A scalar polynomial in a measurable norm with finite moments is integrable. -/
public theorem integrable_polynomial [IsFiniteMeasure P] {X : Ω → ℝ}
    (hm : AEStronglyMeasurable X P) (hX : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (p : ℕ) (hMom : (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) < ⊤) :
    Integrable (fun ω => (1 + X ω) ^ p) P := by
  have hpow : Integrable (fun ω => X ω ^ p) P := by
    refine ⟨(continuous_id.pow p).comp_aestronglyMeasurable hm, ?_⟩
    rw [hasFiniteIntegral_def]
    simpa only [enorm_pow] using hMom
  apply (((integrable_const (1 : ℝ)).add hpow).const_mul (2 ^ p : ℝ)).mono'
    ((continuous_id.pow p).comp_aestronglyMeasurable (aestronglyMeasurable_const.add hm))
  filter_upwards [hX] with ω hω
  change ‖(1 + X ω) ^ p‖ ≤ 2 ^ p * (1 + X ω ^ p)
  rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg zero_le_one hω) _)]
  have hmax : max 1 (X ω) ^ p ≤ 1 + X ω ^ p := by
    rcases le_total (X ω) 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (pow_nonneg hω _)
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
  calc
    (1 + X ω) ^ p ≤ (2 * max 1 (X ω)) ^ p := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [le_max_left 1 (X ω), le_max_right 1 (X ω)]
    _ ≤ 2 ^ p * (1 + X ω ^ p) := by rw [mul_pow]; gcongr

/-- The moment of one plus a norm is controlled by the original moment. -/
public theorem lintegral_polynomial_le [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hm : Measurable X) (hX : ∀ ω, 0 ≤ X ω) (p : ℕ) :
    (∫⁻ ω, ‖(1 + X ω) ^ p‖ₑ ∂P) ≤
      2 ^ p * (1 + ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) := by
  have he (ω : Ω) : ‖(1 + X ω) ^ p‖ₑ ≤ 2 ^ p * (1 + ‖X ω‖ₑ ^ p) := by
    have h₁ : (1 + X ω) ^ p ≤ 2 ^ p * (1 + X ω ^ p) := by
      calc
        _ ≤ (2 * max 1 (X ω)) ^ p := by
          apply pow_le_pow_left₀ (add_nonneg zero_le_one (hX ω))
          linarith only [le_max_left 1 (X ω), le_max_right 1 (X ω)]
        _ ≤ _ := by
          rw [mul_pow]
          gcongr
          rcases le_total (X ω) 1 with h | h
          · rw [max_eq_left h, one_pow]
            exact le_add_of_nonneg_right (pow_nonneg (hX ω) _)
          · rw [max_eq_right h]
            exact le_add_of_nonneg_left zero_le_one
    rw [Real.enorm_of_nonneg (pow_nonneg (add_nonneg zero_le_one (hX ω)) _),
      Real.enorm_of_nonneg (hX ω), ← ENNReal.ofReal_pow (hX ω)]
    simpa only [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add zero_le_one (pow_nonneg (hX ω) _), ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal h₁
  refine (lintegral_mono he).trans_eq ?_
  have hm' : Measurable (fun ω => 1 + ‖X ω‖ₑ ^ p) :=
    measurable_const.add (hm.enorm.pow_const _)
  rw [lintegral_const_mul _ hm']
  congr 1
  exact (lintegral_add_left (μ := P) (f := fun _ => (1 : ℝ≥0∞)) measurable_const
    (fun ω => ‖X ω‖ₑ ^ p)).trans (by rw [lintegral_const, measure_univ, mul_one])

/-- A pointwise bound on a square gives an upper bound on the second norm. -/
public theorem eLpNorm_two_le {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    {G : Ω → ℝ≥0∞} (h : ∀ᵐ ω ∂P, ‖f ω‖ₑ ^ (2 : ℕ) ≤ G ω) :
    eLpNorm f 2 P ≤ (∫⁻ ω, G ω ∂P) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf]
  have he : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [he]
  apply ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
  simpa only [ENNReal.rpow_two] using h

/-- A uniform second-moment bound implies uniform integrability at exponent one. -/
private theorem unifIntegrable_of_two {f : ι → Ω → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) P) {M : ℝ≥0∞}
    (hM : M < ⊤) (hb : ∀ i, eLpNorm (f i) 2 P ≤ M) :
    UnifIntegrable f 1 P := by
  rw [unifIntegrable_iff]
  intro ε hε
  have hlim : Tendsto (fun r : ℝ≥0∞ => M * r ^ ((1 / 2 : ℝ))) (𝓝 0) (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hc
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hc (Or.inr hM.ne)
  obtain ⟨δ, hδ, he⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp
    ((ENNReal.tendsto_nhds_zero.mp hlim) ε hε)
  refine ⟨δ, hδ, fun i A hA => ?_⟩
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict A)
    (p := 1) (q := 2) (by norm_num) ((hf i).mono_measure Measure.restrict_le_self)
  have hu : (P.restrict A) univ = P A := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have heq : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hu, heq] at hh
  exact hh.trans ((mul_le_mul_left
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb i)) _).trans (he hA))

/-- Almost sure convergence and a uniform second moment give convergence of expectations. -/
public theorem tendsto_integral_of_two [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {a : Ω → ℝ}
    (hf : ∀ i, Integrable (f i) P) (ha : Integrable a P)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun i => f i ω) atTop (𝓝 (a ω))) {M : ℝ≥0∞}
    (hM : M < ⊤) (hb : ∀ i, eLpNorm (f i) 2 P ≤ M) :
    Tendsto (fun i => ∫ ω, f i ω ∂P) atTop (𝓝 (∫ ω, a ω ∂P)) := by
  have hm := fun i => (hf i).aestronglyMeasurable
  have h := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.coe_ne_top hm
    (memLp_one_iff_integrable.mpr ha) (unifIntegrable_of_two hm hM hb) hl
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
  intro i
  change ‖(∫ ω, f i ω ∂P) - ∫ ω, a ω ∂P‖ₑ ≤ eLpNorm (f i - a) 1 P
  rw [← integral_sub (hf i) ha, eLpNorm_one_eq_lintegral_enorm ((hf i).sub ha).aestronglyMeasurable]
  exact enorm_integral_le_lintegral_enorm _

end KPZ.Foundations.SemigroupDerivative
