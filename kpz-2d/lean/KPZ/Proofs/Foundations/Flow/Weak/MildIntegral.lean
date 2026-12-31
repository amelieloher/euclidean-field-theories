module

public import KPZ.Proofs.Foundations.Flow.Weak.MildHeat
import KPZ.Proofs.Foundations.Flow.Weak.MildLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Contraction

/-!
# Continuity of the time-integrated heat convolution

An integrable time-dependent bound on the spatial field dominates the
convolution, including as the added terminal regularization tends to zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations

open HeightHeat

/-- Continuity of heat convolution integrated in time, under an integrable
spatial supremum. The nonnegative regularization includes zero. -/
public theorem flowMild_continuous_integral {r t : ℝ} {f : ℝ × Plane → ℝ}
    (hf : Measurable f) {B : ℝ → ℝ} (hB : IntegrableOn B (Icc r t))
    (hfb : ∀ᵐ q ∂volume.restrict (Icc r t), Continuous (fun y => f (q, y)) ∧ ∀ y, |f (q, y)| ≤ B q) :
    Continuous (fun p : ℝ × Plane =>
      ∫ q in Icc r t, heatAverage (t + max p.1 0 - q) (fun y => f (q, y)) p.2) := by
  let T : Measure ℝ := volume.restrict (Icc r t)
  let A (p : ℝ × Plane) (q : ℝ) :=
    heatAverage (t + max p.1 0 - q) (fun y => f (q, y)) p.2
  have ha (p : ℝ × Plane) : Measurable (A p) := by
    have hm : Measurable (fun z : ℝ × Plane => heatKernel (t + max p.1 0 - z.1) (p.2 - z.2)) := by
      unfold heatKernel
      fun_prop
    exact ((hm.mul hf).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable
  have hq : ∀ᵐ q ∂T, q < t := by
    have hne : ∀ᵐ q ∂T, q ≠ t := ae_iff.2 (by simp)
    filter_upwards [hne, ae_restrict_mem (μ := volume) (s := Icc r t) measurableSet_Icc]
      with q hne' hmem using lt_of_le_of_ne hmem.2 hne'
  apply continuous_iff_continuousAt.2
  intro p
  refine tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun z => (ha z).aestronglyMeasurable) ?_ hB ?_
  · apply Eventually.of_forall
    intro z
    filter_upwards [hfb, hq] with q ⟨hcont, hbound⟩ hqp
    rw [Real.norm_eq_abs]
    exact KPZ.Foundations.HeightHeat.heatAverage_abs_bound hcont.measurable hbound
      (by linarith [le_max_right z.1 0]) z.2
  · filter_upwards [hfb, hq] with q ⟨hcont, hbound⟩ hqp
    obtain ⟨V, hV, _, hVt⟩ := flowMild_heat_extension hcont hbound
    have htime (z : ℝ × Plane) : 0 < t + max z.1 0 - q := by linarith [le_max_right z.1 0]
    simp_rw [← hVt _ (htime _)]
    exact (hV.comp (by fun_prop : Continuous (fun z : ℝ × Plane =>
      (t + max z.1 0 - q, z.2)))).continuousAt

end KPZ.Foundations
