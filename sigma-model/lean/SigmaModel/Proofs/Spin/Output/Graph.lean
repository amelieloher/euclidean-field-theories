module

public import SigmaModel.Defs.Spin.Chart
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The fixed-pole graph chart for SpinOutputRegular

Paper 1, L3293–L3295 and L5212–L5218. The clipped chart is smooth in its
coordinates, and on the positive hemisphere it inverts the tangent projection.
-/

public section

open Filter
open scoped Topology RealInnerProductSpace

namespace SigmaModel.SpinOutput

noncomputable section

private theorem tangent_inner {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e) :
    inner ℝ (e : Amb n) (v : Amb n) = 0 := by
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

/-- Tangent projection as a continuous linear map. -/
@[expose] def project {n : ℕ} (e : Sph n) : Amb n →L[ℝ] Bg.SpinTangent e :=
  (ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)).codRestrict _
    (fun x => by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      change inner ℝ (e : Amb n) (Bg.spinProj e x) = 0
      have he : ‖(e : Amb n)‖ = 1 := by simp
      simp [Bg.spinProj, inner_sub_right, real_inner_smul_right, he])

theorem project_coe {n : ℕ} (e : Sph n) (v : Amb n) :
    (project e v : Amb n) = Bg.spinProj e v := rfl

private theorem split_norm_sq {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖v‖ ^ 2 = inner ℝ (e : Amb n) v ^ 2 + ‖project e v‖ ^ 2 := by
  let t := inner ℝ (e : Amb n) v
  have hv : v = t • (e : Amb n) + (project e v : Amb n) := by
    rw [project_coe, Bg.spinProj]
    dsimp only [t]
    abel
  conv_lhs => rw [hv]
  rw [norm_add_sq_real, real_inner_smul_left, tangent_inner, norm_smul,
    show ‖(e : Amb n)‖ = 1 by simp, Real.norm_eq_abs, mul_one, sq_abs]
  simp [t]

theorem project_norm_le {n : ℕ} (e : Sph n) (v : Amb n) : ‖project e v‖ ≤ ‖v‖ := by
  nlinarith [split_norm_sq e v, sq_nonneg (inner ℝ (e : Amb n) v),
    norm_nonneg (project e v), norm_nonneg v]

theorem graph_inverse {n : ℕ} (e v : Sph n) (hv : 0 < inner ℝ (e : Amb n) (v : Amb n)) :
    Bg.spinGraphChart e (project e v) = v := by
  have h := split_norm_sq e (v : Amb n)
  rw [show ‖(v : Amb n)‖ = 1 by simp] at h
  rw [Bg.spinGraphChart, show 1 - ‖project e v‖ ^ 2 =
    inner ℝ (e : Amb n) (v : Amb n) ^ 2 by linarith, Real.sqrt_sq hv.le, project_coe, Bg.spinProj]
  abel

theorem norm_graph {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e) (hv : ‖v‖ ≤ 1) :
    ‖Bg.spinGraphChart e v‖ = 1 := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hc : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hsq : ‖Bg.spinGraphChart e v‖ ^ 2 = 1 := by
    rw [Bg.spinGraphChart, norm_add_sq_real, real_inner_smul_left, tangent_inner, norm_smul,
      he, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, Real.sq_sqrt hc]
    change 1 - ‖v‖ ^ 2 + 2 * (√(1 - ‖v‖ ^ 2) * 0) + ‖v‖ ^ 2 = 1
    ring
  nlinarith [norm_nonneg (Bg.spinGraphChart e v)]

theorem clip_properties {n : ℕ} (e : Sph n) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ (⊤ : ℕ∞) (spinChartClip (e := e) σ) ∧
      (∀ v : Bg.SpinTangent e, ‖spinChartClip σ v‖ ≤ 2 * σ ^ 20) ∧
      ∀ v : Bg.SpinTangent e, ‖v‖ ≤ σ ^ 20 → spinChartClip σ v = v := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨hs, hr, h₁, h₀, _⟩ := hc 1 2 (by norm_num)
  have hσ' : 0 < σ ^ 20 := by positivity
  have hone (v : Bg.SpinTangent e) (hv : ‖v‖ ≤ σ ^ 20) : spinChartClip σ v = v := by
    rw [spinChartClip, h₁ _ ((div_le_iff₀ hσ').2 (by simpa using hv)), one_smul]
  refine ⟨?_, ?_, hone⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro v
    by_cases hv : v = 0
    · subst v
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Bg.SpinTangent e) hσ'] with v hv
      exact hone v (le_of_lt (by simpa using hv))
    · unfold spinChartClip
      exact (hs.contDiffAt.comp v ((contDiffAt_norm ℝ hv).div_const _)).smul contDiffAt_id
  · intro v
    by_cases hv : 2 ≤ ‖v‖ / σ ^ 20
    · rw [spinChartClip, h₀ _ hv, zero_smul, norm_zero]
      positivity
    · rw [spinChartClip, norm_smul, Real.norm_of_nonneg (hr _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hr _).2).trans
        ((div_le_iff₀ hσ').mp (le_of_lt (lt_of_not_ge hv)))

/-- Validity and smoothness of the clipped graph readout. -/
theorem chart_point_graph {n : ℕ} (e : Sph n) {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ)
    (hsmall : g * (2 * σ ^ 20) < 1) :
    (∀ v, (spinChartPoint e g σ v : Amb n) = Bg.spinGraphChart e (g • spinChartClip σ v)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun v => (spinChartPoint e g σ v : Amb n)) := by
  obtain ⟨hclip, hnorm, _⟩ := clip_properties e hσ
  have hnorm' (v : Bg.SpinTangent e) : ‖g • spinChartClip σ v‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    exact (mul_le_mul_of_nonneg_left (hnorm v) hg).trans_lt hsmall
  have he (v : Bg.SpinTangent e) :
      Bg.spinGraphChart e (g • spinChartClip σ v) ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_graph e _ (hnorm' v).le
  have hf (v : Bg.SpinTangent e) :
      (spinChartPoint e g σ v : Amb n) = Bg.spinGraphChart e (g • spinChartClip σ v) := by
    simp only [spinChartPoint, dite_eq_left (he v)]
  refine ⟨hf, ?_⟩
  simp_rw [hf, Bg.spinGraphChart]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun v : Bg.SpinTangent e => g • spinChartClip σ v) :=
    hclip.const_smul g
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun v => Real.sqrt (1 - ‖g • spinChartClip σ v‖ ^ 2)) :=
    (contDiff_const.sub (ContDiff.norm_sq (𝕜 := ℝ) hs)).sqrt fun v => by
      have h := hnorm' v
      nlinarith [norm_nonneg (g • spinChartClip σ v)]
  exact (hh.smul contDiff_const).add ((Bg.SpinTangent e).subtypeL.contDiff.comp hs)

end

end SigmaModel.SpinOutput
