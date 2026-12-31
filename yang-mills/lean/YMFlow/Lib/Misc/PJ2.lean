module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep

/-!
# YMFlow.Lib.Misc.PJ2

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M1.Proofs.Kcompare.DataE`: 
- `YMFlow.M1.Proofs.Kcompare.Wmvt`: `field_expand`
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ}

variable {ε : ℝ} {K : Construction N ε}

end YMFlow.Lib.Misc
end
end

section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Ray

variable {N : ℕ}

/-- The expansion of a field in the basis directions at its links. -/
theorem field_expand {L : ℕ+} (A : Field (Torus L) (Lie N)) :
    A = ∑ p : Link (Torus L) × LieIdx N, inner ℝ (lieBasis N p.2) (A p.1) • atLink p.1 (lieBasis N p.2) := by
  funext e
  rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single e]
  · simp only [Pi.smul_apply, atLink, Pi.single_eq_same]
    exact ((lieBasis N).sum_repr' (A e)).symm
  · intro x _ hx
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [atLink, Ne.symm hx]
  · simp

end YMFlow.Lib.Misc
end
end
