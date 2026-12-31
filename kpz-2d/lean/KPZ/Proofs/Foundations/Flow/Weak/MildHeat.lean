module

import KPZ.Proofs.Common.HeatAverages
public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KPZ.Proofs.Common.CellDecomposition

/-!
# Planar heat averages for the mild equation

Scaling to unit heat time gives continuous extension to time zero. Lattice
unfolding recovers the planar convolution from the cell integral of the
periodized heat kernel.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations

open HeightHeat

/-- Bounded continuous data have a jointly continuous heat average, including at time zero. -/
public theorem flowMild_heat_extension {f : Plane → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    ∃ V : ℝ × Plane → ℝ, Continuous V ∧ (∀ x, V (0, x) = f x) ∧
      ∀ t, 0 < t → ∀ x, V (t, x) = heatAverage t f x := by
  let F (p : ℝ × Plane) (y : Plane) := heatKernel 1 y * f (p.2 + Real.sqrt p.1 • y)
  let V (p : ℝ × Plane) := ∫ y, F p y
  have hc : Continuous V := by
    apply continuous_iff_continuousAt.2
    intro p
    have hK : Integrable (fun y => heatKernel 1 y * B) := by
      have h := (kernel_integrable (show (0 : ℝ) < 1 by norm_num) (0 : Plane)).mul_const B
      simpa only [zero_sub, heatKernel, norm_neg] using h
    apply tendsto_integral_filter_of_dominated_convergence (fun y => heatKernel 1 y * B)
    · exact Eventually.of_forall fun z => (show Continuous (F z) from by
          unfold F heatKernel
          fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall fun y => by
        dsimp only [F]
        rw [norm_mul, Real.norm_of_nonneg (kernel_pos (by norm_num : (0 : ℝ) < 1) _).le, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (kernel_pos (by norm_num : (0 : ℝ) < 1) _).le
    · exact hK
    · exact Eventually.of_forall fun y => (show Continuous (fun p => F p y) from by
          unfold F
          fun_prop).continuousAt.tendsto
  refine ⟨V, hc, fun x => ?_, fun t ht x => (KPZ.heatAverage_scaled ht f x).symm⟩
  have h := kernel_mass (s := 1) (by norm_num) (0 : Plane)
  simp only [zero_sub, heatKernel, norm_neg] at h
  simp only [V, F, Real.sqrt_zero, zero_smul, add_zero, integral_mul_const, heatKernel, h, one_mul]

private theorem heat_unfold_nonnegative {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t) (x : Plane)
    {f : Plane → ℝ} (hf : Measurable f) (hp : IsPeriodic l f) (hfn : ∀ y, 0 ≤ f y)
    (hi : Integrable (fun y => heatKernel t (x - y) * f y)) :
    let a (y : Plane) := periodize l (heatKernel t) (x - y) * f y
    IntegrableOn a (cell l) ∧ (∫ y in cell l, a y) = heatAverage t f x := by
  let Q : Measure Plane := volume.restrict (cell l)
  let a (y : Plane) := periodize l (heatKernel t) (x - y) * f y
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have ham : Measurable a :=
    (((KPZ.freeHeat_periodized_spatial ha ht).1.continuous.measurable).comp
      (measurable_const.sub measurable_id)).mul hf
  have han (y : Plane) : 0 ≤ a y :=
    mul_nonneg (KPZ.freeHeat_periodized_pos ha ht _).le (hfn y)
  have he (y : Plane) : ENNReal.ofReal (a y) =
      ∑' β : lattice l, ENNReal.ofReal (heatKernel t (x - (y + β)) * f (y + β)) := by
    have hb (β : lattice l) : 0 ≤ heatKernel t (x - y - β) * f y :=
      mul_nonneg (kernel_pos ht _).le (hfn y)
    have hs := (KPZ.freeHeat_summable ha ht (x - y)).mul_right (f y)
    dsimp only [a, periodize]
    rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg hb hs]
    congr 1
    funext β
    rw [hp β β.property, sub_add_eq_sub_sub]
  have hlin : (∫⁻ y, ENNReal.ofReal (a y) ∂Q) =
      ∫⁻ y, ENNReal.ofReal (heatKernel t (x - y) * f y) := by
    simp_rw [he]
    exact KPZ.lintegral_cell_tsum_translate hl (by
      have hk : Measurable (fun y => heatKernel t (x - y)) := by unfold heatKernel; fun_prop
      exact (hk.mul hf).ennreal_ofReal)
  have hin : ∀ᵐ y ∂volume, 0 ≤ heatKernel t (x - y) * f y :=
    Eventually.of_forall fun y => mul_nonneg (kernel_pos ht _).le (hfn y)
  have hia : Integrable a Q := ⟨ham.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall han), hlin,
      ← hasFiniteIntegral_iff_ofReal hin]
    exact hi.2⟩
  refine ⟨hia, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall han) hia.1,
    hlin, heatAverage, integral_eq_lintegral_of_nonneg_ae hin hi.1]

/-- Integrating a periodized heat kernel on the cell against bounded periodic data gives
the planar heat convolution, with both integrands integrable. -/
public theorem flowMild_heat_unfold {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {t : ℝ} (ht : 0 < t) (x : Plane) {f : Plane → ℝ} (hf : Measurable f) (hp : IsPeriodic l f)
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    IntegrableOn (fun y => periodize l (heatKernel t) (x - y) * f y) (cell l) ∧
      (∫ y in cell l, periodize l (heatKernel t) (x - y) * f y) = heatAverage t f x := by
  let f₁ (y : Plane) := max (f y) 0
  let f₂ (y : Plane) := max (-f y) 0
  have h₁ : ∀ y, 0 ≤ f₁ y := fun _ => le_max_right _ _
  have h₂ : ∀ y, 0 ≤ f₂ y := fun _ => le_max_right _ _
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have hB₁ (y : Plane) : |f₁ y| ≤ B := by
    rw [abs_of_nonneg (h₁ y)]
    exact max_le ((le_abs_self _).trans (hB y)) hB₀
  have hB₂ (y : Plane) : |f₂ y| ≤ B := by
    rw [abs_of_nonneg (h₂ y)]
    exact max_le ((neg_le_abs _).trans (hB y)) hB₀
  have hp₁ : IsPeriodic l f₁ := fun a ha y => by simp only [f₁, hp a ha]
  have hp₂ : IsPeriodic l f₂ := fun a ha y => by simp only [f₂, hp a ha]
  have hm₁ : Measurable f₁ := hf.max measurable_const
  have hm₂ : Measurable f₂ := hf.neg.max measurable_const
  have hi₁ := heatAverage_integrable hm₁ hB₁ ht x
  have hi₂ := heatAverage_integrable hm₂ hB₂ ht x
  obtain ⟨hI₁, heq₁⟩ := heat_unfold_nonnegative hl hlt ht x hm₁ hp₁ h₁ hi₁
  obtain ⟨hI₂, heq₂⟩ := heat_unfold_nonnegative hl hlt ht x hm₂ hp₂ h₂ hi₂
  have he (y : Plane) : f y = f₁ y - f₂ y := by
    by_cases h : 0 ≤ f y
    · rw [show f₁ y = f y from max_eq_left h,
        show f₂ y = 0 from max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have h' := (lt_of_not_ge h).le
      rw [show f₁ y = 0 from max_eq_right h',
        show f₂ y = -f y from max_eq_left (neg_nonneg.mpr h'), zero_sub, neg_neg]
  refine ⟨(hI₁.sub hI₂).congr (Eventually.of_forall fun y => ?_), ?_⟩
  · simp only [Pi.sub_apply]
    rw [← mul_sub, ← he]
  · have hsub (y : Plane) : periodize l (heatKernel t) (x - y) * f y =
        periodize l (heatKernel t) (x - y) * f₁ y -
          periodize l (heatKernel t) (x - y) * f₂ y := by rw [← mul_sub, ← he]
    simp_rw [hsub]
    rw [integral_sub hI₁ hI₂, heq₁, heq₂]
    unfold heatAverage
    rw [← integral_sub hi₁ hi₂]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by dsimp only; rw [← mul_sub, ← he]

end KPZ.Foundations
