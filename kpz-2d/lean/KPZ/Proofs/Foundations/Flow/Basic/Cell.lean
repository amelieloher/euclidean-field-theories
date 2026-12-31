module

public import KPZ.Defs.Flow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import KPZ.Proofs.Common.Cell

/-!
# Integrating continuous functions over the torus cell

Compact containment gives Bochner integrability and continuity in the external
parameters. Positivity uses that the open cell has positive Lebesgue measure.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZ.Foundations.FlowProof

private theorem volume_cell_pos {l : ℝ≥0∞} (hl : 0 < l) : 0 < volume (cell l) := by
  have ho : IsOpen (cell l) := by
    have he : cell l = ⋂ i : Fin 2, {x : Plane | ENNReal.ofReal (2 * |x i|) < l} := by
      ext x
      simp only [cell, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (ENNReal.continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i).abs))
      continuous_const
  apply ho.measure_pos volume
  refine ⟨0, fun i => ?_⟩
  simpa only [PiLp.zero_apply, abs_zero, mul_zero, ENNReal.ofReal_zero] using hl

theorem integrable_cell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : Continuous f) : IntegrableOn f (cell l) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (KPZ.cell_subset_ball hl hlt)

theorem integral_cell_pos {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    0 < ∫ x in cell l, f x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le)
    (integrable_cell hl hlt hf)]
  have he : Function.support f = univ := eq_univ_of_forall (fun x => (hpos x).ne')
  rw [he, Measure.restrict_apply_univ]
  exact volume_cell_pos hl

theorem continuous_cell_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : X → Plane → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y in cell l, f x y) := by
  have hm : (volume.restrict (cell l)).restrict (Metric.closedBall (0 : Plane) l.toReal) =
      volume.restrict (cell l) := by
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_right.mpr]
    exact KPZ.cell_subset_ball hl hlt
  simpa only [hm] using continuous_parametric_integral_of_continuous
    (μ := volume.restrict (cell l)) hf (isCompact_closedBall (0 : Plane) l.toReal)

end KPZ.Foundations.FlowProof
