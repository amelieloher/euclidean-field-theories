module

public import KPZ.Defs.Products
public import KPZ.Statements.Window
public import KPZ.Proofs.Sec09a.LocalTest.SeriesLower
public import KPZ.Proofs.Sec08.RemovalRatio.Interaction
import KPZ.Proofs.Sec08.RemovalRatio.Segment
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# The relative bridge's excess exponential mean

Steps 2 and 3 of the proof of Lemma 9.10. With both difference endpoints
bounded, the interacting bridge has a uniform excess over the free mean one.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

private theorem pairPotential_le_periodize (η : Mollifier) {l : ℝ≥0∞}
    {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (x : Plane) :
    pairPotential η d v x ≤ periodize l (pairPotential η d v) x := by
  by_cases h : l = ⊤
  · rw [h, periodize_top]
  · classical
    have hl' : l.toReal ≠ 0 := (ENNReal.toReal_pos hl.ne' h).ne'
    obtain ⟨B, hB⟩ := Foundations.Profile.periodize_eq_sum_on_ball hl' (S := ‖x‖)
      (f := pairPotential η d v) (R := d / 4) (fun z hz => by
        rw [pairPotential, resolvent_rescale_autocorr_vanishes η hd hz, mul_zero])
    let z : lattice l := ⟨0, zero_mem_lattice l⟩
    rw [periodize, tsum_eq_sum (hB x le_rfl)]
    by_cases hz : z ∈ B
    · have hp := Finset.single_le_sum (f := fun b : lattice l => pairPotential η d v (x - b))
        (fun i _ => mul_nonneg hv (resolvent_rescale_autocorr_nonneg η _)) hz
      simpa only [z, sub_zero] using hp
    · have hzero := hB x le_rfl z hz
      simp only [z, sub_zero] at hzero
      rw [hzero]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg hv (resolvent_rescale_autocorr_nonneg η _)

/-- The heat kernel at duration one half is positive and at most one. -/
public theorem halfHeat_pos_le_one (p : Plane) :
    0 < heatKernel (1 / 2) p ∧ heatKernel (1 / 2) p ≤ 1 := by
  refine ⟨KPZ.Foundations.HeightHeat.kernel_pos (by norm_num) _, ?_⟩
  unfold heatKernel
  have he : Real.exp (-‖p‖ ^ 2 / (2 * (1 / 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  calc
    _ ≤ (2 * Real.pi * (1 / 2))⁻¹ := mul_le_of_le_one_right (by positivity) he
    _ = Real.pi⁻¹ := by ring_nf
    _ ≤ 1 := (inv_le_one₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])

private theorem pairInteraction_planar (η : Mollifier) {Cw d v : ℝ} (hCw : 1 ≤ Cw)
    (hw : TwoSidedWindow Cw d v) (x x' y y' : Plane)
    (hx : ‖x - x'‖ ≤ 4) (hy : ‖y - y'‖ ≤ 4) :
    1 + ENNReal.ofReal (heatLower ^ 2 / (256 * (Cw + 1))) ≤
      ∫⁻ p : Path × Path, Removal.interaction (pairPotential η d v) 0 (1 / 4) (p.1 - p.2)
        ∂(bridge 0 (1 / 4) x y).prod (bridge 0 (1 / 4) x' y') := by
  have has := (moments_continuous_periodized_pairPotential (v := v) (l := ⊤)
    η hw.d_pos (by simp : (0 : ℝ≥0∞) < ⊤)).measurable
  have hm := Removal.ratio_relative_full η d v ⊤ has (by norm_num : (0 : ℝ) < 1 / 4)
    x x' y y' 0
  have h := relativeKernel_local_lower η hCw hw hx hy
  rw [← hm] at h
  simp only [periodize_top, smul_zero, sub_zero, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h
  let k := ENNReal.ofReal (heatKernel (1 / 2) (y - y' - (x - x')))
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (halfHeat_pos_le_one _).1).ne'
  have hk₁ : k ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (halfHeat_pos_le_one _).2
  apply (ENNReal.mul_le_mul_iff_right hk ENNReal.ofReal_ne_top).1
  rw [mul_add, mul_one]
  exact ((add_le_add_right (mul_le_of_le_one_left' hk₁) k).trans h)

/-- The exponential pair interaction exceeds one by a positive amount when both difference
positions are bounded. The bound holds on the plane and on the lifted torus. -/
public theorem pairInteraction_local_lower (η : Mollifier) {Cw d v : ℝ} (hCw : 1 ≤ Cw)
    (hw : TwoSidedWindow Cw d v) {l : ℝ≥0∞} (hl : 0 < l) (a : ℝ)
    (x x' y y' : Plane) (hx : ‖x - x'‖ ≤ 4) (hy : ‖y - y'‖ ≤ 4) :
    1 + ENNReal.ofReal (heatLower ^ 2 / (256 * (Cw + 1))) ≤
      ∫⁻ p : Path × Path, Removal.interaction (periodize l (pairPotential η d v)) a (a + 1 / 4)
        (p.1 - p.2) ∂(bridge a (a + 1 / 4) x y).prod (bridge a (a + 1 / 4) x' y') := by
  have hW := (moments_continuous_periodized_pairPotential (v := v) (l := l) η hw.d_pos hl).measurable
  have hshift := Removal.ratio_interaction_translate hW a (a + 1 / 4) (1 / 4)
    x x' y y' (F := 1) measurable_const
  have htime : a + 1 / 4 - a = 1 / 4 := by ring
  simp only [htime, Pi.one_apply, mul_one] at hshift
  rw [hshift]
  refine (pairInteraction_planar η hCw hw x x' y y' hx hy).trans ?_
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hC := moments_continuous_periodized_pairPotential (v := v) (l := l) η hw.d_pos hl
  have hp : Continuous fun z => pairPotential η d v z :=
    continuous_const.mul (resolvent_continuous_rescale_autocorr η d)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hp.comp (p.1 - p.2).continuous).intervalIntegrable _ _)
    ((hC.comp (p.1 - p.2).continuous).intervalIntegrable _ _)
  exact fun q _ => pairPotential_le_periodize η hw.d_pos hw.v_pos.le hl ((p.1 - p.2) q)

end KPZ.LocalTest
