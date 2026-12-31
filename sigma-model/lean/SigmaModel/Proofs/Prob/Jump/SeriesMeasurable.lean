module

public import SigmaModel.Statements.Prob.Jump
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# ProbJumpSeriesMeasurable
P2:L2087. Measurability of parameter-dependent Markov iterates and their sum.

-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

namespace ProbJump

/-- Every parameter-dependent iterate of a measurable function is measurable
for an s-finite kernel. -/
theorem measurable_iterate {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
    (P : Kernel (A × S) S) [IsSFiniteKernel P] (f : A × S → ℝ)
    (hf : Measurable f) (k : ℕ) : Measurable (probMarkovIterate P f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have h : StronglyMeasurable
        (fun p : (A × S) × S => probMarkovIterate P f k (p.1.1, p.2)) :=
      (ih.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
    exact (h.integral_kernel_prod_right' (κ := P)).measurable

end ProbJump

theorem ProbJumpSeriesMeasurable.proof : ProbJumpSeriesMeasurable.Stmt := by
  intro A S _ _ P _ f hf _
  exact Measurable.tsum (fun k => ProbJump.measurable_iterate P f hf k)

end SigmaModel
