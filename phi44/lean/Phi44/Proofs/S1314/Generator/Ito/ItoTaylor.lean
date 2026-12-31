module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Taylor estimate for the additive-noise Itô expansion

The Itô step at paper line 4993 uses a second-order expansion whose remainder
is uniformly small relative to the squared increment on every closed ball.
The proof uses the mean value inequality first for the derivative and then
for the remainder.
-/

open Filter Metric Set
open scoped Topology

namespace Phi44.Proofs.Generator.Ito

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a closed ball, the second-order Taylor remainder is bounded by an
arbitrarily small multiple of the squared displacement for nearby points. -/
public theorem ou_taylor_quadratic_remainder {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : E, ‖p‖ ≤ R → ∀ q : E, ‖q‖ ≤ R → ‖q - p‖ ≤ δ →
      |F q - F p - fderiv ℝ F p (q - p) -
        (1 / 2) * fderiv ℝ (fderiv ℝ F) p (q - p) (q - p)| ≤ ε * ‖q - p‖ ^ 2 := by
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ F)) := (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hDF1 : Differentiable ℝ (fderiv ℝ F) := hD.differentiable one_ne_zero
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hcpt : IsCompact (closedBall (0 : E) R) := isCompact_closedBall _ _
  have huc : UniformContinuousOn (fderiv ℝ (fderiv ℝ F)) (closedBall (0 : E) R) :=
    hcpt.uniformContinuousOn_of_continuous hD2.continuousOn
  have huc2 : @UniformContinuousOn E (E →L[ℝ] E →L[ℝ] ℝ) PseudoMetricSpace.toUniformSpace
      PseudoMetricSpace.toUniformSpace (fderiv ℝ (fderiv ℝ F)) (closedBall (0 : E) R) := huc
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff_le.1 huc2 ε hε
  refine ⟨ρ, hρ, fun p hp q hq hpq => ?_⟩
  set r := ‖q - p‖ with hr
  set s : Set E := closedBall (0 : E) R ∩ closedBall p r with hs
  have hsc : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hps : p ∈ s := ⟨by simpa using hp, mem_closedBall_self (norm_nonneg _)⟩
  have hqs : q ∈ s := ⟨by simpa using hq, by simp [hr, dist_eq_norm, norm_sub_rev]⟩
  have hsub : ∀ z ∈ s, ‖z - p‖ ≤ r := fun z hz => by
    have := hz.2
    rwa [mem_closedBall, dist_eq_norm] at this
  -- first mean value inequality, for `DF`
  have h1 : ∀ x ∈ s, ‖fderiv ℝ F x - fderiv ℝ F p - fderiv ℝ (fderiv ℝ F) p (x - p)‖ ≤
      ε * ‖x - p‖ := by
    intro x hx
    have hbd : ∀ z ∈ s ∩ closedBall p ‖x - p‖,
        ‖fderiv ℝ (fderiv ℝ F) z - fderiv ℝ (fderiv ℝ F) p‖ ≤ ε := by
      intro z hz
      rw [← dist_eq_norm (a := fderiv ℝ (fderiv ℝ F) z)]
      refine hu z hz.1.1 p (mem_closedBall_zero_iff.2 hp) ?_
      have h2 := hz.2
      rw [mem_closedBall, dist_eq_norm] at h2
      rw [dist_eq_norm]
      exact h2.trans ((hsub x hx).trans hpq)
    have hcv : Convex ℝ (s ∩ closedBall p ‖x - p‖) := hsc.inter (convex_closedBall _ _)
    have := hcv.norm_image_sub_le_of_norm_fderiv_le' (f := fderiv ℝ F)
      (φ := fderiv ℝ (fderiv ℝ F) p) (C := ε) (x := p) (y := x)
      (fun z _ => hDF1 z) hbd ⟨hps, mem_closedBall_self (norm_nonneg _)⟩
      ⟨hx, by simp [dist_eq_norm, norm_sub_rev]⟩
    exact this
  -- the remainder function
  set B := fderiv ℝ (fderiv ℝ F) p with hB
  have hsym : ∀ v w, B v w = B w v :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq
  let Φ : E → ℝ := fun x => F x - fderiv ℝ F p (x - p) - (1 / 2) * B (x - p) (x - p)
  have hΦ : ∀ x, HasFDerivAt Φ (fderiv ℝ F x - fderiv ℝ F p - B (x - p)) x := by
    intro x
    have e1 : HasFDerivAt F (fderiv ℝ F x) x := (hF1 x).hasFDerivAt
    have e2 : HasFDerivAt (fun y : E => fderiv ℝ F p (y - p)) (fderiv ℝ F p) x := by
      have hu : HasFDerivAt (fun y : E => y - p) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const p
      have := (fderiv ℝ F p).hasFDerivAt.comp x hu
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    have e3 : HasFDerivAt (fun y : E => B (y - p) (y - p)) ((B (x - p)) + B.flip (x - p)) x := by
      have hc : HasFDerivAt (fun y : E => B (y - p)) B x := by
        have hu : HasFDerivAt (fun y : E => y - p) (ContinuousLinearMap.id ℝ E) x :=
          (hasFDerivAt_id x).sub_const p
        have := B.hasFDerivAt.comp x hu
        rw [ContinuousLinearMap.comp_id] at this
        exact this
      have hu : HasFDerivAt (fun y : E => y - p) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const p
      have := hc.clm_apply hu
      simpa using this
    have e4 : (B (x - p)) + B.flip (x - p) = (2 : ℝ) • B (x - p) := by
      ext v
      have h := hsym v (x - p)
      simp only [map_sub, sub_apply] at h
      simp [two_smul]
      linarith
    have := (e1.sub e2).sub (e3.const_mul (1 / 2))
    convert this using 1
    rw [e4]
    ext v
    simp
  have h2 : ∀ x ∈ s, ‖fderiv ℝ Φ x‖ ≤ ε * r := by
    intro x hx
    rw [(hΦ x).fderiv]
    refine (h1 x hx).trans ?_
    exact mul_le_mul_of_nonneg_left (hsub x hx) hε.le
  have hΦd : ∀ x ∈ s, DifferentiableAt ℝ Φ x := fun x _ => (hΦ x).differentiableAt
  have hmv := hsc.norm_image_sub_le_of_norm_fderiv_le hΦd h2 hps hqs
  have hΦp : Φ p = F p := by simp [Φ]
  have hΦq : Φ q - Φ p = F q - F p - fderiv ℝ F p (q - p) - (1 / 2) * B (q - p) (q - p) := by
    simp only [Φ, sub_self, map_zero, mul_zero]
    ring
  rw [← hΦq]
  have := hmv
  rw [Real.norm_eq_abs] at this
  calc |Φ q - Φ p| ≤ ε * r * ‖q - p‖ := this
    _ = ε * ‖q - p‖ ^ 2 := by rw [hr]; ring

end Phi44.Proofs.Generator.Ito
