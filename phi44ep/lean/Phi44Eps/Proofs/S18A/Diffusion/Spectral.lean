module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
import Phi44Eps.Proofs.Foundations.LaplaceTransforms.Calculus

/-!
# The normalised Laplace transform of a time correlation

Paper `paper/phi44eps.tex`, lines 7581–7591. Let `L(t) = ∫ e^{-ut} σ(du)` with a finite measure `σ` on `(0,∞)` of mass `E > 0`, and `S(ω) = ∫₀^∞ ω e^{-ωt} L(t)/E dt`. With the probability measure
`ν = σ/E`, `S(ω) = ∫ ω/(ω+u) ν(du)`; `ω S'(ω) = ∫ ωu/(ω+u)² ν(du)` lies in `(0,¼]`; and `S` increases from `0` to `1`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.BlockDiffusion

variable {σ : Measure ℝ} {L : ℝ → ℝ}

/-- `S(ω) = ∫₀^∞ ω e^{-ωt} L(t)/E dt`. -/
@[expose] noncomputable def laplaceRatio (L : ℝ → ℝ) (E ω : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), ω * Real.exp (-ω * t) * (L t / E)

/-- `E S(ω) = E - ∫ u/(u+ω) dσ`. -/
private theorem laplaceRatio_eq (h : IsLaplaceTransform σ L) {E : ℝ} (hE : 0 < E) (hL : L 0 = E) {ω : ℝ} (hω : 0 < ω) :
    laplaceRatio L E ω = 1 - E⁻¹ * ∫ u, u / (u + ω) ∂σ := by
  have h1 := ((laplaceTransformCalculus σ L h).2.2.1 ω hω).2.2.2.1
  have h2 : laplaceRatio L E ω = E⁻¹ * (ω * ∫ t in Ioi (0 : ℝ), Real.exp (-ω * t) * L t) := by
    rw [laplaceRatio, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [div_eq_mul_inv]
    ring
  rw [h2, ← h1, hL]
  field_simp
  ring

private theorem ae_pos (h0 : σ (Iic 0) = 0) : ∀ᵐ u ∂σ, 0 < u := by
  rw [ae_iff]
  simp only [not_lt]
  exact h0

private theorem integrable_quotient [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 < u) {ω : ℝ} (hω : 0 < ω) : Integrable (fun u => u / (u + ω)) σ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Measurable fun u : ℝ => u / (u + ω)).aestronglyMeasurable ?_
  filter_upwards [hσ] with u hu
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
  linarith

private theorem integrable_derivative [IsFiniteMeasure σ] (hσ : ∀ᵐ u ∂σ, 0 < u) {ω : ℝ} (hω : 0 < ω) : Integrable (fun u => ω * (u / (u + ω) ^ 2)) σ := by
  refine (integrable_const (1 / 4 : ℝ)).mono' (by fun_prop : Measurable fun u : ℝ => ω * (u / (u + ω) ^ 2)).aestronglyMeasurable ?_
  filter_upwards [hσ] with u hu
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (u - ω)]

/-- `E S(ω) = ∫ ω/(u+ω) dσ`. -/
theorem mul_laplaceRatio (h : IsLaplaceTransform σ L) (h0 : σ (Iic 0) = 0) {E : ℝ} (hE : 0 < E) (hm : σ.real univ = E) (hL : L 0 = E) {ω : ℝ} (hω : 0 < ω) :
    laplaceRatio L E ω * E = ∫ u, ω / (u + ω) ∂σ := by
  have hfin := h.isFiniteMeasure
  have hσ := ae_pos h0
  have h1 : ∫ u, ω / (u + ω) ∂σ = ∫ u, (1 - u / (u + ω)) ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [hσ] with u hu
    have : u + ω ≠ 0 := by positivity
    field_simp
    ring
  rw [h1, integral_sub (integrable_const 1) (integrable_quotient hσ hω), integral_const, hm, smul_eq_mul, mul_one, laplaceRatio_eq h hE hL hω]
  field_simp

/-- **The facts of e.exist.slope** for a Laplace transform. -/
theorem laplaceRatio_facts (h : IsLaplaceTransform σ L) (h0 : σ (Iic 0) = 0) {E : ℝ} (hE : 0 < E) (hm : σ.real univ = E) (hL : L 0 = E) :
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧ ∀ ω : ℝ, 0 < ω → laplaceRatio L E ω = ∫ x, ω / (ω + x) ∂ν) ∧
    (∀ ω : ℝ, 0 < ω → IntegrableOn (fun t => Real.exp (-ω * t) * L t) (Ioi 0) ∧
      DifferentiableAt ℝ (laplaceRatio L E) ω ∧ 0 ≤ ω * deriv (laplaceRatio L E) ω ∧ ω * deriv (laplaceRatio L E) ω ≤ 1 / 4) ∧
    StrictMonoOn (laplaceRatio L E) (Ioi 0) ∧ Tendsto (laplaceRatio L E) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (laplaceRatio L E) atTop (𝓝 1) := by
  have hfin := h.isFiniteMeasure
  have hσ := ae_pos h0
  obtain ⟨-, -, hκ, hzero, htop, -⟩ := laplaceTransformCalculus σ L h
  have hd (ω : ℝ) (hω : 0 < ω) : HasDerivAt (laplaceRatio L E) (E⁻¹ * ∫ u, u / (u + ω) ^ 2 ∂σ) ω := by
    have h1 := ((hκ ω hω).2.2.2.2.const_mul E⁻¹).const_sub 1
    rw [mul_neg, neg_neg] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hω] with k hk using laplaceRatio_eq h hE hL hk
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hm
    exact hE.ne hm
  have hpos (ω : ℝ) (hω : 0 < ω) : 0 < ∫ u, ω * (u / (u + ω) ^ 2) ∂σ := by
    have h1 : 0 ≤ᵐ[σ] fun u => ω * (u / (u + ω) ^ 2) := by
      filter_upwards [hσ] with u hu
      simp only [Pi.zero_apply]
      positivity
    refine (integral_nonneg_of_ae h1).lt_of_ne fun h2 => hσ0 ?_
    have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 (integrable_derivative hσ hω)).1 h2.symm
    rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [h3, hσ] with u hu hu0
    have : 0 < ω * (u / (u + ω) ^ 2) := by positivity
    exact this.ne' hu
  have hdpos (ω : ℝ) (hω : 0 < ω) : 0 < E⁻¹ * ∫ u, u / (u + ω) ^ 2 ∂σ := by
    have h1 := hpos ω hω
    rw [integral_const_mul] at h1
    exact mul_pos (inv_pos.2 hE) (pos_of_mul_pos_right h1 hω.le)
  refine ⟨⟨(σ univ)⁻¹ • σ, ⟨?_⟩, ?_, fun ω hω => ?_⟩, fun ω hω => ⟨(hκ ω hω).2.2.1, (hd ω hω).differentiableAt, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 hσ0) (measure_ne_top σ _)]
  · rw [Measure.smul_apply, h0, smul_zero]
  · rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hm, smul_eq_mul, ← mul_right_inj' hE.ne', mul_inv_cancel_left₀ hE.ne', mul_comm, mul_laplaceRatio h h0 hE hm hL hω]
    simp only [add_comm]
  · rw [(hd ω hω).deriv]
    exact (mul_pos hω (hdpos ω hω)).le
  · rw [(hd ω hω).deriv]
    have h1 : ∫ u, ω * (u / (u + ω) ^ 2) ∂σ ≤ ∫ _u, (1 / 4 : ℝ) ∂σ := by
      refine integral_mono_ae (integrable_derivative hσ hω) (integrable_const _) ?_
      filter_upwards [hσ] with u hu
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (u - ω)]
    rw [integral_const_mul, integral_const, hm, smul_eq_mul] at h1
    calc ω * (E⁻¹ * ∫ u, u / (u + ω) ^ 2 ∂σ) = E⁻¹ * (ω * ∫ u, u / (u + ω) ^ 2 ∂σ) := by ring
      _ ≤ E⁻¹ * (E * (1 / 4)) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hE).le
      _ = 1 / 4 := inv_mul_cancel_left₀ hE.ne' _
  · refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun ω hω => (hd ω hω).continuousAt.continuousWithinAt) fun ω hω => ?_
    rw [interior_Ioi] at hω
    rw [(hd ω hω).deriv]
    exact hdpos ω hω
  · have h1 : σ.real (Ioi 0) = E := by
      rw [← hm, measureReal_def, measureReal_def, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top σ _), h0, tsub_zero]
    have h2 := (hzero.const_mul E⁻¹).const_sub 1
    rw [h1, inv_mul_cancel₀ hE.ne', sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω using (laplaceRatio_eq h hE hL hω).symm
  · have h2 := (htop.const_mul E⁻¹).const_sub 1
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ω hω using (laplaceRatio_eq h hE hL hω).symm

end Phi44Eps.Proofs.BlockDiffusion
