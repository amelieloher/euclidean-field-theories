module

public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import SigmaModel.Proofs.FieldLimit.Weights.Cells

/-! Localized integrable test weights for FieldValueAnchor, L7890–L7896 and L7954. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldValueAnchor

open Bg Bg.Cell

/-- Cutting off and restoring the mass is an L¹ contraction also for signed
integrable profiles. -/
theorem localization_integrable {ζ h f : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) (hf : Integrable f) {m : ℝ} (hm : 1 ≤ m) :
    let g := fieldLocalize ζ h m f
    Integrable g ∧ (∫ x, g x) = ∫ x, f x ∧
      (∫ x, |g x|) ≤ ∫ x, |f x| ∧ (∀ x, 2 * m < ‖x‖ → g x = 0) := by
  let cut : E2 → ℝ := fun x => ζ (m⁻¹ • x)
  let u := fun x => cut x * f x
  let v := fun x => (1 - cut x) * f x
  let c := ∫ x, v x
  have hc : Continuous cut := hζ.smooth.continuous.comp (by fun_prop)
  have hcut (x : E2) := hζ.unitInterval (m⁻¹ • x)
  have hhi : Integrable h := hh.smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx => by
      rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun h => hx (hh.support x h))
  have hu : Integrable u := by
    apply hf.norm.mono' (hc.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      dsimp [u]
      rw [abs_mul, abs_of_nonneg (hcut x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hcut x).2
  have hv : Integrable v := by
    apply hf.norm.mono' ((continuous_const.sub hc).measurable.aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      dsimp [v]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hcut x).2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hcut x).1])
  have hg : Integrable (fun x => u x + c * h x) := hu.add (hhi.const_mul _)
  change Integrable (fun x => u x + c * h x) ∧ _ ∧ _ ∧ _
  refine ⟨hg, ?_, ?_, ?_⟩
  · change (∫ x, u x + c * h x) = _
    rw [integral_add hu (hhi.const_mul _), integral_const_mul, hh.integral, mul_one]
    rw [← integral_add hu hv]
    congr 1
    funext x
    dsimp [u, v]
    ring
  · change (∫ x, |u x + c * h x|) ≤ _
    have hbound := integral_mono (hg.abs) (hu.abs.add ((hhi.const_mul c).abs))
      (fun x => abs_add_le (u x) (c * h x))
    change (∫ x, |u x + c * h x|) ≤ ∫ x, |u x| + |c * h x| at hbound
    rw [integral_add hu.abs (hhi.const_mul c).abs] at hbound
    have hch : (∫ x, |c * h x|) = |c| := by
      simp_rw [abs_mul, abs_of_nonneg (hh.nonneg _)]
      rw [integral_const_mul, hh.integral, mul_one]
    rw [hch] at hbound
    have hcv : |c| ≤ ∫ x, |v x| := by
      simpa [c, Real.norm_eq_abs] using norm_integral_le_integral_norm v
    refine hbound.trans ((add_le_add_right hcv _).trans_eq ?_)
    rw [← integral_add hu.abs hv.abs]
    congr 1
    funext x
    dsimp [u, v]
    rw [abs_mul, abs_of_nonneg (hcut x).1, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hcut x).2)]
    ring
  · intro x hx
    have hmx : 2 < ‖m⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
      exact (lt_div_iff₀ (by linarith : 0 < m)).mpr hx
    have hzx := hζ.zero _ hmx
    have hhx := hh.support x (by linarith)
    simp [fieldLocalize, hzx, hhx]

/-- The localized anchor remains nonnegative. -/
theorem localization_nonneg {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) (m : ℝ) (x : E2) :
    0 ≤ fieldLocalize ζ h m h x := by
  unfold fieldLocalize
  exact add_nonneg (mul_nonneg (hζ.unitInterval _).1 (hh.nonneg _))
    (mul_nonneg (integral_nonneg fun y =>
      mul_nonneg (sub_nonneg.mpr (hζ.unitInterval _).2) (hh.nonneg _)) (hh.nonneg _))

/-- A localized test has finite cell weights supported within the ancestor's radius. -/
theorem weight_radius {g : E2 → ℝ} {m : ℝ} (hm : 2 ≤ m)
    (hg : ∀ x, 2 * m < ‖x‖ → g x = 0) {z : Lattice}
    (hz : fieldWeight m⁻¹ g z ≠ 0) :
    Bg.latticeRadius z ≤ 4 * m ^ 2 := by
  have hx : ∃ x ∈ gridCell 0 m⁻¹ z, g x ≠ 0 := by
    by_contra! hn
    apply hz
    unfold fieldWeight Bg.cellMass
    rw [setIntegral_congr_fun (measurableSet_gridCell 0 m⁻¹ z) (g := fun _ => 0) hn]
    simp
  obtain ⟨x, hx, hnx⟩ := hx
  have hxn : ‖x‖ ≤ 2 * m := le_of_not_gt fun h => hnx (hg x h)
  have hcoord (i : Fin 2) : |(z i : ℝ)| ≤ 2 * m ^ 2 + 1 := by
    have hxi : |x i| ≤ 2 * m :=
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖)
        |>.trans hxn
    have hfl := (mem_gridCell_iff 0 x (by positivity : 0 < m⁻¹) z).mp hx i
    simp only [PiLp.zero_apply, sub_zero, div_inv_eq_mul] at hfl
    have h₁ := Int.floor_le (x i * m)
    have h₂ := Int.lt_floor_add_one (x i * m)
    rw [hfl] at h₁ h₂
    obtain ⟨hl, hu⟩ := abs_le.mp hxi
    have hl' := mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ m)
    have hu' := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ m)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hn := norm_sq_le_of_coords (WithLp.toLp 2 (fun i => (z i : ℝ))) hcoord
  change Bg.latticeRadius z ^ 2 ≤ _ at hn
  have hms : 4 ≤ m ^ 2 := by nlinarith
  have hbound : 2 * (2 * m ^ 2 + 1) ^ 2 ≤ (4 * m ^ 2) ^ 2 := by nlinarith
  exact le_of_sq_le_sq (hn.trans hbound) (by positivity)

/-- A finite partition supporting all the weights of an integrable test. -/
theorem weights {ζ h f : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) (hf : Integrable f) {m : ℝ} (hm : 2 ≤ m) :
    let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
    ∃ s : Finset Lattice, (∀ z ∉ s, w z = 0) ∧
      (∀ z ∈ s, Bg.latticeRadius z ≤ 4 * m ^ 2) ∧
      (∑ z ∈ s, w z) = ∫ x, f x ∧
      (∑ z ∈ s, |w z|) ≤ ∫ x, |f x| := by
  classical
  let g := fieldLocalize ζ h m f
  let w := fieldWeight m⁻¹ g
  obtain ⟨hi, hm', habs, hs⟩ := localization_integrable hζ hh hf (by linarith : 1 ≤ m)
  have hfin : (Function.support w).Finite := cellMass_finite_support hs 0 (by positivity)
  let s := hfin.toFinset
  have hw (z : Lattice) (hz : z ∉ s) : w z = 0 := by
    by_contra h
    exact hz (hfin.mem_toFinset.mpr h)
  refine ⟨s, hw, fun z hz => weight_radius hm hs (hfin.mem_toFinset.mp hz), ?_, ?_⟩
  · change ∑ z ∈ s, w z = _
    have hsum : (∑' z, w z) = ∑ z ∈ s, w z := tsum_eq_sum hw
    exact hsum.symm.trans ((hasSum_gridIntegral 0 (by positivity : 0 < m⁻¹) hi).tsum_eq.trans hm')
  · change (∑ z ∈ s, |w z|) ≤ _
    have hsum : (∑' z, |w z|) = ∑ z ∈ s, |w z| :=
      tsum_eq_sum (fun z hz => by rw [hw z hz, abs_zero])
    exact hsum.symm.le.trans ((cellMass_tsum_abs_le hi 0 (by positivity : 0 < m⁻¹)).trans habs)

end SigmaModel.FieldValueAnchor
