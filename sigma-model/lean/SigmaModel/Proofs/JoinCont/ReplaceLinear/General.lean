module

public import SigmaModel.Defs.JoinCont.Path
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
General facts used for `JoinContReplaceLinear`, P2:L4137–4141: the half Dirichlet energy of a
disk does not change under a translation and dilation of the plane, open and closed disks have
the same energy, and the first order Taylor estimate from a bound for the second derivative.
-/

public section

open MeasureTheory Set

namespace SigmaModel
namespace JoinContReplaceLinear

/-- The energy density of a translated and dilated map. No differentiability is needed. -/
theorem density_rescale (q : E2 → Amb 3) (z x : E2) (η : ℝ) :
    insertionEnergyDensity (fun y => q (η⁻¹ • (y - z))) x =
      (η⁻¹) ^ 2 * insertionEnergyDensity q (η⁻¹ • (x - z)) := by
  have hf : fderiv ℝ (fun y => q (η⁻¹ • (y - z))) x = η⁻¹ • fderiv ℝ q (η⁻¹ • (x - z)) := by
    rw [fderiv_comp_sub (f := fun y => q (η⁻¹ • y))]
    exact fderiv_comp_smul (𝕜 := ℝ) (f := q) η⁻¹
  simp only [insertionEnergyDensity, hf, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, ← Finset.mul_sum]
  ring

/-- The half Dirichlet energy of a disk is invariant under translations and dilations. -/
theorem energy_ball_rescale (q : E2 → Amb 3) (z : E2) {η : ℝ} (hη : 0 < η) (ρ : ℝ) :
    joinContEnergy (fun x => q (η⁻¹ • (x - z))) (Metric.ball z (η * ρ)) =
      joinContEnergy q (Metric.ball 0 ρ) := by
  have hmem (x : E2) : x ∈ Metric.ball z (η * ρ) ↔ η⁻¹ • (x - z) ∈ Metric.ball (0 : E2) ρ := by
    rw [Metric.mem_ball, mem_ball_zero_iff, dist_eq_norm, norm_smul, norm_inv,
      Real.norm_of_nonneg hη.le, inv_mul_lt_iff₀ hη]
  set G : E2 → ℝ := (Metric.ball 0 ρ).indicator (insertionEnergyDensity q) with hG
  have h (x : E2) : (Metric.ball z (η * ρ)).indicator
      (insertionEnergyDensity fun y => q (η⁻¹ • (y - z))) x =
        (η⁻¹) ^ 2 * G (η⁻¹ • (x - z)) := by
    by_cases hx : x ∈ Metric.ball z (η * ρ)
    · rw [hG, indicator_of_mem hx, indicator_of_mem ((hmem x).1 hx), density_rescale q z x η]
    · rw [hG, indicator_of_notMem hx, indicator_of_notMem (mt (hmem x).2 hx), mul_zero]
  unfold joinContEnergy
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    integral_congr_ae (ae_of_all _ h), integral_const_mul,
    integral_sub_right_eq_self (fun x => G (η⁻¹ • x)) z,
    Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_nonneg (sq_nonneg η), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hη.ne', one_pow, one_mul,
    hG]

/-- The circle has no area, so a closed disk and the open disk have the same energy. -/
theorem energy_closedBall (q : E2 → Amb 3) (z : E2) (s : ℝ) :
    joinContEnergy q (Metric.closedBall z s) = joinContEnergy q (Metric.ball z s) := by
  refine setIntegral_congr_set ?_
  rw [← Metric.ball_union_sphere]
  exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (Measure.addHaar_sphere volume z s))

/-- First order Taylor estimates on a disk inside the domain of a `C²` map, for the derivative
and for the map, from a bound for the second derivative. -/
theorem taylor_of_second_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) {z : E} {s C : ℝ} (hsub : Metric.closedBall z s ⊆ U)
    (h2 : ∀ x ∈ Metric.closedBall z s, ‖iteratedFDeriv ℝ 2 F x‖ ≤ C)
    {x : E} (hx : x ∈ Metric.closedBall z s) :
    ‖fderiv ℝ F x - fderiv ℝ F z‖ ≤ C * ‖x - z‖ ∧
      ‖F x - F z - fderiv ℝ F z (x - z)‖ ≤ C * ‖x - z‖ * ‖x - z‖ := by
  have hxs : ‖x - z‖ ≤ s := mem_closedBall_iff_norm.1 hx
  set B := Metric.closedBall z ‖x - z‖ with hB
  have hBs : B ⊆ Metric.closedBall z s := Metric.closedBall_subset_closedBall hxs
  have hzB : z ∈ B := Metric.mem_closedBall_self (norm_nonneg _)
  have hxB : x ∈ B := mem_closedBall_iff_norm.2 le_rfl
  have hC : 0 ≤ C := (norm_nonneg _).trans (h2 z (hBs hzB))
  have hat (w : E) (hw : w ∈ B) : ContDiffAt ℝ 2 F w := hF.contDiffAt (hU.mem_nhds (hsub (hBs hw)))
  have hd (w : E) (hw : w ∈ B) : ‖fderiv ℝ F w - fderiv ℝ F z‖ ≤ C * ‖x - z‖ := by
    have h := (convex_closedBall z ‖x - z‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ F) (C := C)
      (fun a ha => ((hat a ha).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      (fun a ha => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact h2 a (hBs ha)) hzB hw
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hw) hC)
  exact ⟨hd x hxB, (convex_closedBall z ‖x - z‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun a ha => (hat a ha).differentiableAt two_ne_zero) hd hzB hxB⟩

end JoinContReplaceLinear
end SigmaModel
