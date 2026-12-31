module

public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Foundations.Flow.Adapted.GaussianMoments
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.Flow.Primitive.Profiles

/-! Identification of the finite-time noise tests in Step 2 of the proof of Lemma 7.1.
Taking a difference of two spatial evaluations cancels the subtracted constant mode. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.LinearExpansion

theorem heatFlow_change_variables {s : ℝ} (hs : 0 < s) (f : Plane → ℝ) (x : Plane) :
    heatFlow s f x = ∫ y, heatKernel s (x-y) * f y := by
  rw [heatFlow, ite_eq_left hs]
  have h := (Measure.measurePreserving_sub_left (volume : Measure Plane) x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding (fun y => heatKernel s (x-y) * f y)
  simpa only [Function.comp_apply, sub_sub_cancel] using h

private theorem restrict_profile {l : ℝ≥0∞} {F : ℝ × Plane → ℝ}
    (hF : MemLp F 2 (spaceTimeMeasure l)) {r t : ℝ} :
    ⇑(restrictTest (Icc r t ×ˢ (univ : Set Plane)) (hF.toLp F)) =ᵐ[spaceTimeMeasure l]
      (Icc r t ×ˢ (univ : Set Plane)).indicator F := by
  let S := Icc r t ×ˢ (univ : Set Plane)
  have h := (Lp.memLp (hF.toLp F)).indicator
    (measurableSet_Icc.prod MeasurableSet.univ : MeasurableSet S)
  rw [restrictTest, dite_eq_left h]
  refine h.coeFn_toLp.trans ?_
  filter_upwards [hF.coeFn_toLp] with z hz
  change S.indicator (hF.toLp F) z = S.indicator F z
  by_cases hmem : z ∈ S
  · simpa only [indicator_of_mem hmem] using hz
  · simp only [indicator_of_notMem hmem]

theorem noise_test_difference (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    {r t : ℝ} (x y : Plane) {gx gy : NoiseSpace l}
    (hgx : ⇑gx =ᵐ[spaceTimeMeasure l] fun z => (Icc r t).indicator 1 z.1 * Real.sqrt v *
      ∫ w, heatKernel (t-z.1) (x-w) * periodize l (rescale d η) (w-z.2))
    (hgy : ⇑gy =ᵐ[spaceTimeMeasure l] fun z => (Icc r t).indicator 1 z.1 * Real.sqrt v *
      ∫ w, heatKernel (t-z.1) (y-w) * periodize l (rescale d η) (w-z.2))
    (hx : MemLp (stationaryHeatProfile η d l 1 t x) 2 (spaceTimeMeasure l))
    (hy : MemLp (stationaryHeatProfile η d l 1 t y) 2 (spaceTimeMeasure l)) :
    gx - gy = Real.sqrt v •
      (restrictTest (Icc r t ×ˢ univ) (hx.toLp _) -
        restrictTest (Icc r t ×ˢ univ) (hy.toLp _)) := by
  let fx := restrictTest (Icc r t ×ˢ univ) (hx.toLp _)
  let fy := restrictTest (Icc r t ×ˢ univ) (hy.toLp _)
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub gx gy, Lp.coeFn_smul (Real.sqrt v) (fx - fy),
    Lp.coeFn_sub fx fy, hgx, hgy, restrict_profile hx (r := r) (t := t),
    restrict_profile hy (r := r) (t := t), KPZ.Foundations.Primitive.ae_time_ne l t] with z h₁ h₂
      h₃ h₄ h₅ h₆ h₇ hz
  rw [h₁, h₂]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₃ ⊢
  rw [h₃, h₄, h₅, h₆, h₇]
  by_cases hs : z.1 ∈ Icc r t
  · have hs' : z.1 < t := lt_of_le_of_ne hs.2 hz
    have hmem : z ∈ Icc r t ×ˢ (univ : Set Plane) := ⟨hs, mem_univ _⟩
    have hshift (a : Plane) :
        heatFlow (t-z.1) (periodize l (rescale d η)) (a-z.2) =
          ∫ w, heatKernel (t-z.1) (a-w) * periodize l (rescale d η) (w-z.2) := by
      rw [← heatFlow_change_variables (sub_pos.mpr hs') (fun w =>
        periodize l (rescale d η) (w-z.2)) a]
      simp only [heatFlow, ite_eq_left (sub_pos.mpr hs'), sub_right_comm a]
    simp only [indicator_of_mem hs, indicator_of_mem hmem, Pi.one_apply, one_mul,
      stationaryHeatProfile, ite_eq_left hs', hshift]
    ring
  · have hmem : z ∉ Icc r t ×ˢ (univ : Set Plane) := fun h => hs h.1
    simp only [indicator_of_notMem hs, indicator_of_notMem hmem, zero_mul, sub_self, mul_zero]

end KPZ.LinearExpansion
