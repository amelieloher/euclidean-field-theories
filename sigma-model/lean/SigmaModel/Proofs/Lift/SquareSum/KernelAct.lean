module

public import SigmaModel.Defs.Lift.Square
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Finite kernel actions on random arrays

Linearity and moment closure for the gradient and band actions in
`LiftSquareSum`, L4175–L4178 and L4232–L4234.
-/

public section

namespace SigmaModel

open MeasureTheory
open scoped ENNReal

/-- Kernel action commutes with finite sums of random arrays. -/
theorem liftKernelAct_finsetSum {I J Ω E S : Type*} [Fintype J]
    [AddCommMonoid E] [Module ℝ E] (K : I → J → ℝ)
    (s : Finset S) (f : S → J → Ω → E) :
    liftKernelAct K (∑ j ∈ s, f j) = ∑ j ∈ s, liftKernelAct K (f j) := by
  funext i ω
  simp only [liftKernelAct, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- Each row of a finite real kernel preserves finite moments. -/
theorem liftKernelAct_memLp {I J Ω E : Type*} [Fintype J] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞}
    (K : I → J → ℝ) (f : J → Ω → E) (hf : ∀ j, MemLp (f j) p μ) (i : I) :
    MemLp (liftKernelAct K f i) p μ :=
  memLp_finsetSum Finset.univ (fun j _ => (hf j).const_smul (K i j))

end SigmaModel
