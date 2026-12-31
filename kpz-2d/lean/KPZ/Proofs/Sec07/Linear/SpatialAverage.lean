module

public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import KPZ.Proofs.Foundations.HeatDuhamel.Bochner
import KPZ.Proofs.Sec05.Value.Cell
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.Calculus.MeanValue

/-! A local spatial averaging bound on the torus for the pointwise estimate
of Step 1 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace KPZ.LinearExpansion

open Foundations.HeatDuhamel

theorem sup_norm_by_spatial_average {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {f : Height} (hf : IsPeriodic l f) (hs : ContDiff ℝ (1 : ℕ∞) (f : Plane → ℝ))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    spatialCnNorm 0 f ≤ ENNReal.ofReal
      ((16 / Real.pi / ε^2) * (∫ y in cell l, |f y|) +
        (ε/4) * (spatialCnNorm 1 f).toReal) := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hl₁ : 1 ≤ l.toReal := by
    have h := ENNReal.toReal_mono hlt.ne hl
    rwa [ENNReal.toReal_one] at h
  let δ := ε/4
  let B := closedBall (0 : Plane) δ
  let A := (spatialCnNorm 1 f).toReal
  let I := ∫ y in cell l, |f y|
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hfin := spatialCnNorm_lt_top hl₀ hlt hs hf
  have hD (x : Plane) : ‖fderiv ℝ f x‖ ≤ A := by
    rw [← norm_iteratedFDeriv_one]
    exact norm_iterated_le_toReal le_rfl hfin x
  have hB : B ⊆ cell l := by
    intro x hx i
    have hx' : ‖x‖ ≤ δ := by simpa only [B, mem_closedBall, dist_zero_right] using hx
    have hc : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hi := hc.trans hx'
    rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    dsimp only [δ] at hi
    linarith
  have hvol : volume.real B = δ^2 * Real.pi := by
    dsimp only [B]
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hBfin : volume B ≠ ⊤ := (measure_mono hB).trans_lt
    (by rw [KPZ.Foundations.Tools.volume_cell_eq hl₀ hlt]; exact ENNReal.ofReal_lt_top) |>.ne
  obtain ⟨K, hK⟩ := Foundations.Tools.bounded_of_periodic hl₀ hlt hf
  have hval (x : Plane) : |f x| ≤ (16 / Real.pi / ε^2)*I + δ*A := by
    have hI : IntegrableOn (fun y => |f (y+x)|) (cell l) :=
      integrable_cell_of_bound hl₀ hlt
        (continuous_abs.measurable.comp (f.continuous.measurable.comp (measurable_id.add_const x)))
        (fun y => by simpa only [Real.norm_eq_abs, abs_abs] using hK (y+x))
    have hmean : ∀ y ∈ B, |f x| - δ * A ≤ |f (y+x)| := by
      intro y hy
      have hy' : ‖y‖ ≤ δ := by simpa only [B, mem_closedBall, dist_zero_right] using hy
      have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
        (fun z _ => hs.differentiable (by decide) z) (fun z _ => hD z) convex_univ
        (mem_univ (y+x)) (mem_univ x)
      rw [show x - (y+x) = -y by abel, norm_neg, Real.norm_eq_abs] at hd
      have hb := mul_le_mul_of_nonneg_left hy' hA
      linarith only [hd, hb, abs_sub_abs_le_abs_sub (f x) (f (y+x)), mul_comm A δ]
    have hInt := setIntegral_mono_on (integrableOn_const hBfin) (hI.mono_set hB)
      measurableSet_closedBall hmean
    rw [setIntegral_const, smul_eq_mul, hvol] at hInt
    have hsplit := setIntegral_mono_set hI (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ hB)
    have hshift := ValueProof.integral_cell_translate hl₀ hlt
      (f := fun y => |f y|) (fun a ha y => congrArg abs (hf a ha y)) x
    rw [hshift] at hsplit
    have hdiv : |f x| - δ * A ≤ I / (δ^2 * Real.pi) :=
      (le_div_iff₀ (show 0 < δ^2 * Real.pi by positivity)).mpr
        (mul_comm (|f x| - δ*A) _ ▸ hInt.trans hsplit)
    have he : I / (δ^2 * Real.pi) = (16 / Real.pi / ε^2)*I := by
      dsimp only [δ]
      field_simp [Real.pi_ne_zero, hε.ne']; ring
    rw [he] at hdiv
    linarith
  unfold spatialCnNorm
  refine iSup_le fun i => iSup_le fun x => ?_
  have hi : (i : ℕ) = 0 := by omega
  rw [hi, ← ofReal_norm, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (hval x)

theorem spatial_average_moment {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Height} (hm : Measurable F) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, eLpNorm (fun ω => F ω x) p P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => ∫ x in cell l, |F ω x|) p P ≤ ENNReal.ofReal (l.toReal^2 * B) := by
  let μ := (volume : Measure Plane).restrict (cell l)
  let m := ENNReal.ofReal (l.toReal^2)
  have hlr := ENNReal.toReal_pos hl.ne' hlt.ne
  have hm₀ : m ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hmm : m ≠ ⊤ := ENNReal.ofReal_ne_top
  let ν := m⁻¹ • μ
  let : IsProbabilityMeasure ν := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, KPZ.Foundations.Tools.volume_cell_eq hl
      hlt]
    exact ENNReal.inv_mul_cancel hm₀ hmm⟩
  have hF : Measurable (fun z : Plane × Ω => |F z.2 z.1|) :=
    have he : Continuous (fun z : Height × Plane => z.1 z.2) := continuous_eval
    continuous_abs.measurable.comp
      (he.measurable.comp ((hm.comp measurable_snd).prodMk measurable_fst))
  have hFn (x : Plane) : eLpNorm (fun ω => |F ω x|) p P ≤ ENNReal.ofReal B := by
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm (fun ω => F ω x)
      ((ContinuousMap.measurable_eval x).comp hm).aestronglyMeasurable).trans_le (h x)
  obtain ⟨_, hb⟩ := averaged_moment (ν := ν) hF hp hpt hB hFn
  have he (ω : Ω) : (∫ x, |F ω x| ∂ν) = (l.toReal^2)⁻¹ * ∫ x in cell l, |F ω x| := by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have hEq : (fun ω => ∫ x in cell l, |F ω x|) =
      (l.toReal^2) • (fun ω => ∫ x, |F ω x| ∂ν) := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, he, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hEq, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_right hb _

end KPZ.LinearExpansion
