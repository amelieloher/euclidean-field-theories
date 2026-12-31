module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import KPZ.Proofs.Sanity
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.CellDecomposition

/-!
# Unfolding lattice-periodic tests

The fundamental-cell argument gives the lower-integral identities
needed in Steps 2 and 4 of the proof of Lemma 8.5.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise Topology

namespace KPZ.Removal

/-- Test the sum of translates against a nonnegative periodic function. -/
public theorem ratio_lintegral_periodized_mul {l : ℝ≥0∞} (hl : 0 < l)
    {f g : Plane → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hper : ∀ (x : Plane) (β : lattice l), g (x + β) = g x) :
    (∫⁻ y in cell l, (∑' β : lattice l, f (y + β)) * g y) = ∫⁻ y, f y * g y := by
  rw [← KPZ.lintegral_cell_tsum_translate hl (show Measurable (fun y => f y * g y) from hf.mul hg)]
  refine lintegral_congr fun y => ?_
  simp only [hper, ENNReal.tsum_mul_right]

/-- The nonnegative periodisation dominates the planar squared norm. -/
public theorem ratio_lintegral_sq_le_periodized {l : ℝ≥0∞} (hl : 0 < l)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ^ 2) ≤ ∫⁻ y in cell l, (∑' β : lattice l, f (y + β)) ^ 2 := by
  rw [← KPZ.lintegral_cell_tsum_translate hl (hf.pow_const 2)]
  apply lintegral_mono
  intro y
  change (∑' β : lattice l, f (y + β) ^ 2) ≤ (∑' β : lattice l, f (y + β)) ^ 2
  rw [pow_two, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun β => ?_
  rw [pow_two]
  exact mul_le_mul_right (ENNReal.le_tsum (f := fun b : lattice l => f (y + b)) β) (f (y + β))

end KPZ.Removal
