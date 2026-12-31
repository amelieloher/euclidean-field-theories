module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
import KPZ.Proofs.Sec05.Contacts.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Spatial cutoff for heat comparison in a contact cylinder

A Gaussian from an interior source can be multiplied by this cutoff. Its
gradient points toward the source half-space throughout the transition
region, so the gradient cross term in the heat operator has the required sign.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

private noncomputable def cutoffStart : ℝ := (9 / 16) ^ 2
private noncomputable def cutoffEnd : ℝ := (2 / 3) ^ 2
private noncomputable def cutoffWall : ℝ := (3 / 4) ^ 2

private noncomputable def cutoffFactor (t : ℝ) : ℝ :=
  (1 - (t / cutoffWall) * Real.smoothTransition ((t - cutoffStart) / (cutoffEnd - cutoffStart))) ^ 2

/-- Smooth radial weight vanishing at radius (3/4). -/
public noncomputable def contactHeatCutoff (x : Plane) : ℝ :=
  cutoffFactor (‖x‖ ^ 2)

private theorem cutoffFactor_smooth : ContDiff ℝ 2 cutoffFactor := by
  unfold cutoffFactor
  have h : ContDiff ℝ 2
      (fun t : ℝ => Real.smoothTransition ((t - cutoffStart) / (cutoffEnd - cutoffStart))) :=
    (Real.smoothTransition.contDiff (n := 2)).comp (by fun_prop)
  exact (contDiff_const.sub ((contDiff_id.div_const cutoffWall).mul h)).pow 2

public theorem contactHeatCutoff_smooth : ContDiff ℝ 2 contactHeatCutoff :=
  cutoffFactor_smooth.comp (contDiff_norm_sq ℝ)

public theorem contactHeatCutoff_nonneg (x : Plane) : 0 ≤ contactHeatCutoff x := by
  unfold contactHeatCutoff cutoffFactor
  exact sq_nonneg _

private theorem cutoffFactor_eq_one {t : ℝ} (ht : t ≤ cutoffStart) : cutoffFactor t = 1 := by
  unfold cutoffFactor
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by norm_num [cutoffEnd, cutoffStart]))]
  ring

public theorem contactHeatCutoff_eq_one {x : Plane} (hx : ‖x‖ ≤ 9 / 16) :
    contactHeatCutoff x = 1 :=
  cutoffFactor_eq_one (pow_le_pow_left₀ (norm_nonneg x) hx 2)

private theorem cutoffFactor_poly {t : ℝ} (ht : cutoffEnd ≤ t) :
    cutoffFactor t = (1 - t / cutoffWall) ^ 2 := by
  unfold cutoffFactor
  rw [Real.smoothTransition.one_of_one_le
    ((one_le_div (by norm_num [cutoffEnd, cutoffStart])).mpr (by linarith only [ht])), mul_one]

public theorem contactHeatCutoff_eq_zero {x : Plane} (hx : ‖x‖ = 3 / 4) :
    contactHeatCutoff x = 0 := by
  unfold contactHeatCutoff
  rw [hx, cutoffFactor_poly (by norm_num [cutoffEnd])]
  norm_num [cutoffWall]

private theorem cutoffFactor_mono : AntitoneOn cutoffFactor (Icc 0 cutoffWall) := by
  intro u hu v hv huv
  let T (t : ℝ) := Real.smoothTransition ((t - cutoffStart) / (cutoffEnd - cutoffStart))
  have hT : T u ≤ T v := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right huv _) (by norm_num [cutoffEnd, cutoffStart]))
  have hdu : 0 ≤ u / cutoffWall := by
    exact div_nonneg hu.1 (by norm_num [cutoffWall])
  have hdv : v / cutoffWall ≤ 1 := (div_le_one₀ (by norm_num [cutoffWall])).mpr hv.2
  have hpos : 0 ≤ 1 - (v / cutoffWall) * T v :=
    sub_nonneg.mpr (calc
      (v / cutoffWall) * T v ≤ (v / cutoffWall) * 1 := mul_le_mul_of_nonneg_left
        (Real.smoothTransition.le_one _) (div_nonneg hv.1 (by norm_num [cutoffWall]))
      _ ≤ 1 := by rwa [mul_one])
  have hm : (u / cutoffWall) * T u ≤ (v / cutoffWall) * T v := by
    exact mul_le_mul (div_le_div_of_nonneg_right huv (by norm_num [cutoffWall])) hT
      (Real.smoothTransition.nonneg _) (div_nonneg hv.1 (by norm_num [cutoffWall]))
  exact pow_le_pow_left₀ hpos (sub_le_sub_left hm 1) 2

public theorem contactHeatCutoff_le_one {x : Plane} (hx : ‖x‖ ≤ 3 / 4) :
    contactHeatCutoff x ≤ 1 := by
  have h := cutoffFactor_mono (show (0 : ℝ) ∈ Icc 0 cutoffWall from
    ⟨le_rfl, by norm_num [cutoffWall]⟩)
    (show ‖x‖ ^ 2 ∈ Icc 0 cutoffWall from ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg x) hx 2⟩)
    (sq_nonneg _)
  rw [cutoffFactor_eq_one (t := 0) (by norm_num [cutoffStart])] at h
  exact h

private theorem cutoffFactor_deriv_nonpos {t : ℝ} (ht : t ∈ Ioo 0 cutoffWall) :
    deriv cutoffFactor t ≤ 0 := by
  rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
  exact (cutoffFactor_mono.mono Ioo_subset_Icc_self).derivWithin_nonpos

/-- The spatial cross term has favorable sign for sources in the flat part of the cutoff. -/
public theorem contactHeatCutoff_inner_nonpos {x y : Plane}
    (hx : ‖x‖ < 3 / 4) (hy : ‖y‖ ≤ 9 / 16) :
    ⟪gradient contactHeatCutoff x, x - y⟫ ≤ 0 := by
  have hd (x : Plane) : gradient contactHeatCutoff x =
      (2 * deriv cutoffFactor (‖x‖ ^ 2)) • x := by
    apply (toDual ℝ Plane).injective
    simp only [toDual_gradient, map_smul]
    have h := ((cutoffFactor_smooth.differentiable (by norm_num) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fderiv
    change fderiv ℝ contactHeatCutoff x = _ at h
    rw [h]
    ext v
    simp only [two_nsmul, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, toDual_apply_apply]
    ring
  rw [hd, real_inner_smul_left]
  by_cases h : ‖x‖ < 9 / 16
  · have hlt : ‖x‖ ^ 2 < cutoffStart :=
      pow_lt_pow_left₀ h (norm_nonneg x) (by decide)
    have he : cutoffFactor =ᶠ[𝓝 (‖x‖ ^ 2)] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hlt] with _ hh
      exact cutoffFactor_eq_one hh.le
    rw [he.deriv_eq, deriv_const, mul_zero, zero_mul]
  · have hxy : ‖y‖ ≤ ‖x‖ := hy.trans (not_lt.mp h)
    have hd' := cutoffFactor_deriv_nonpos
      (show ‖x‖ ^ 2 ∈ Ioo 0 cutoffWall from
        ⟨sq_pos_of_pos ((by norm_num : (0 : ℝ) < 9 / 16).trans_le (not_lt.mp h)),
          pow_lt_pow_left₀ hx (norm_nonneg x) (by decide)⟩)
    have hi : 0 ≤ ⟪x, x - y⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      exact sub_nonneg.mpr ((real_inner_le_norm x y).trans
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hxy (norm_nonneg x)))
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hd') hi

private theorem cutoffFactor_lower {t : ℝ} (ht : t ∈ Icc 0 cutoffWall) :
    (1 - t / cutoffWall) ^ 2 ≤ cutoffFactor t := by
  have hp : 0 < cutoffWall := by norm_num [cutoffWall]
  apply pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one₀ hp).mpr ht.2)) _ 2
  exact sub_le_sub_left (mul_le_of_le_one_right (div_nonneg ht.1 hp.le)
    (Real.smoothTransition.le_one _)) _

private theorem cutoff_laplacian_outer {x : Plane} (hx : 11 / 16 < ‖x‖) :
    0 ≤ Δ contactHeatCutoff x := by
  have hlt : cutoffEnd < ‖x‖ ^ 2 := (by norm_num [cutoffEnd] :
    cutoffEnd < (11 / 16 : ℝ) ^ 2).trans (pow_lt_pow_left₀ hx (by norm_num) (by decide))
  let g : Plane → ℝ := fun y => 1 - (cutoffWall⁻¹ * ‖y‖ ^ 2)
  have he : contactHeatCutoff =ᶠ[𝓝 x] fun y => g y * g y := by
    have hh : Continuous (fun y : Plane => ‖y‖ ^ 2) := by fun_prop
    have hy' : ∀ᶠ y in 𝓝 x, cutoffEnd < ‖y‖ ^ 2 := hh.continuousAt (Ioi_mem_nhds hlt)
    filter_upwards [hy'] with y hy
    unfold contactHeatCutoff
    rw [cutoffFactor_poly hy.le]
    simp only [g, div_eq_mul_inv, mul_comm, pow_two]
  rw [(laplacian_congr_nhds he).eq_of_nhds]
  have hq : ContDiff ℝ 2 (fun y : Plane => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hg : ContDiff ℝ 2 g := contDiff_const.sub (contDiff_const.mul hq)
  have hD : Δ g x = -cutoffWall⁻¹ * 4 := by
    unfold g
    have heq : (fun y : Plane => 1 - cutoffWall⁻¹ * ‖y‖ ^ 2) =
        (fun _ : Plane => 1) - cutoffWall⁻¹ • (fun y => ‖y‖ ^ 2) := rfl
    have hq' : ContDiffAt ℝ 2 (cutoffWall⁻¹ • (fun y : Plane => ‖y‖ ^ 2)) x :=
      (hq.const_smul cutoffWall⁻¹).contDiffAt
    rw [heq, (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Plane => (1 : ℝ)) x).laplacian_sub
      hq', laplacian_const, Pi.zero_apply, zero_sub,
      laplacian_smul _ hq.contDiffAt, smul_eq_mul, contact_laplacian_norm_sq]
    norm_num [Plane, neg_mul]
  have hG : gradient g x = (-(2 * cutoffWall⁻¹)) • x := by
    apply (toDual ℝ Plane).injective
    simp only [toDual_gradient, map_smul]
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul cutoffWall⁻¹
    have h' := (h.const_sub 1).fderiv
    rw [show fderiv ℝ g x = _ from h']
    ext v
    simp only [neg_apply, smul_apply, smul_eq_mul, two_nsmul, add_apply,
      innerSL_apply_apply, toDual_apply_apply]
    ring
  rw [contact_laplacian_mul hg.contDiffAt hg.contDiffAt, hD, hG, real_inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq]
  unfold g
  norm_num [cutoffWall]
  have hsq := pow_lt_pow_left₀ hx (by norm_num : (0 : ℝ) ≤ 11 / 16) (by decide : 2 ≠ 0)
  nlinarith only [hsq]

/-- The adverse Laplacian term can be absorbed by a constant exponential in time. -/
public theorem contactHeatCutoff_laplacian_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Plane, ‖x‖ < 3 / 4 →
      -C * contactHeatCutoff x ≤ Δ contactHeatCutoff x := by
  let R : ℝ := 11 / 16
  let m := (1 - R ^ 2 / cutoffWall) ^ 2
  have hm : 0 < m := by norm_num [m, R, cutoffWall]
  have hc : Continuous (Δ contactHeatCutoff) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_eval_const _).comp (contactHeatCutoff_smooth.continuous_iteratedFDeriv
        (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 2))
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn hc.continuousOn
  let C := |M| / m
  have hC : 0 ≤ C := div_nonneg (abs_nonneg M) hm.le
  refine ⟨C, hC, fun x hx => ?_⟩
  rcases le_or_gt ‖x‖ R with h | h
  · have hq := pow_le_pow_left₀ (norm_nonneg x) h 2
    have hlow : m ≤ contactHeatCutoff x := by
      have hw : 0 < cutoffWall := by norm_num [cutoffWall]
      have hR : R ^ 2 ≤ cutoffWall := by norm_num [R, cutoffWall]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one₀ hw).mpr hR))
        (sub_le_sub_left (div_le_div_of_nonneg_right hq hw.le) 1) 2).trans
        (cutoffFactor_lower ⟨sq_nonneg _, hq.trans hR⟩)
    have hnorm := hM x (by simpa only [mem_closedBall, dist_zero_right] using h)
    have hmul := mul_le_mul_of_nonneg_left hlow hC
    have he : C * m = |M| := div_mul_cancel₀ _ hm.ne'
    rw [he] at hmul
    rw [Real.norm_eq_abs] at hnorm
    have hl := (abs_le.mp hnorm).1
    nlinarith only [hl, hmul, le_abs_self M]
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC)
      (contactHeatCutoff_nonneg x)).trans (cutoff_laplacian_outer h)

end KPZ.Contacts
