module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import YMFlow.Defs.Group
public import YMFlow.Defs.Lattice
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Torus
public import YMFlow.M2.Statements.Flow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Paper.Defs.S8

/-!
# YMFlow.Lib.OneStep.PJ1

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.Output.TorusBA`: `secondDerivBounds_mono`
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.OneStep

open MeasureTheory Set Metric Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem secondDerivBounds_mono {W : LocalTerms N c Cj} {C C' : ℝ} (h : SecondDerivBounds W C) (hC : C ≤ C') :
    SecondDerivBounds W C' := by
  refine ⟨fun A => ⟨(h.1 A).1, (h.1 A).2.trans ?_⟩, fun k => (h.2 k).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right hC (by positivity)

end YMFlow.Lib.OneStep
end
end
