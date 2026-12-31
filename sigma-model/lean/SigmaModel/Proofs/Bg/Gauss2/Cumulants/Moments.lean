module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Integrability of the finite products in the cumulant formulas

Used for `LeonovShiryaev` and `JointCumulantLinearCombination` at L6547–6554.
The Hölder induction adapts the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Cumul/Basic.lean`.

-/

public section

open Finset MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.Bg.Cumulants

private theorem holderDouble (p : ℝ≥0) :
    ENNReal.HolderTriple (↑(p + p) : ENNReal) ↑(p + p) ↑p := by
  constructor
  push_cast
  rw [← two_mul, ← two_mul, ENNReal.mul_inv, ← mul_assoc, ENNReal.mul_inv_cancel]
  · simp
  · norm_num
  · simp
  · exact Or.inl (by norm_num)
  · exact Or.inl (by simp)

theorem memLp_finsetProd {Ω I 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : I → Ω → 𝕜}
    (hX : ∀ i, ∀ p : ℝ≥0, MemLp (X i) p μ) (s : Finset I) (p : ℝ≥0) :
    MemLp (fun x => ∏ i ∈ s, X i x) p μ := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simpa only [prod_empty] using memLp_const (μ := μ) (p := (p : ENNReal)) (1 : 𝕜)
  | insert i s hi ih =>
    simpa only [prod_insert hi] using
      (hX i (p + p)).fun_mul (ih (p + p)) (hpqr := holderDouble p)

end SigmaModel.Bg.Cumulants
