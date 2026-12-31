module

import KPZ.Proofs.Foundations.HeatDuhamel.Measurable
public import KPZ.Defs.Heights
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth heights form a Borel set

The graph of the bundled derivative is closed by the fundamental theorem of
calculus on line segments. Lusin–Souslin gives a Borel domain and a measurable
bundled differentiation map on it. Iterate for each finite order.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Uniformity

namespace KPZ.Foundations.StationaryProof

theorem measurableSet_smooth :
    MeasurableSet {h : Height | ContDiff ℝ (⊤ : ℕ∞) h} := by
  have he : {h : Height | ContDiff ℝ (⊤ : ℕ∞) h} =
      ⋂ n : ℕ, {h : Height | ContDiff ℝ n h} := by
    ext h
    simpa only [mem_ofPred_eq, mem_iInter] using (contDiff_infty (𝕜 := ℝ) (f := h))
  rw [he]
  apply MeasurableSet.iInter
  intro n
  rw [BorelSpace.measurable_eq (α := Height)]
  exact HeatDuhamel.measurableSet_contDiff_nat n ℝ

end KPZ.Foundations.StationaryProof
