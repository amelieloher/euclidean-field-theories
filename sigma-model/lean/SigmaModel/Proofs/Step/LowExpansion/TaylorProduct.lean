module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Cast

/-!
Taylor coefficient algebra for the parameter expansion in LowExpansionParts (L2038).

The multiplication proof adapts Mathlib's
`Mathlib/NumberTheory/ModularForms/QExpansion.lean`, `qExpansion_mul` (Apache 2.0).
-/

public section

namespace SigmaModel.LowExpansionAux

/-- Normalized Taylor coefficients obey the Cauchy product through the available order. -/
theorem taylor_product_coeff (f g : ℝ → ℝ) (x : ℝ) (j : ℕ)
    (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x) :
    (j.factorial : ℝ)⁻¹ * iteratedDeriv j (f * g) x =
      ∑ p ∈ Finset.antidiagonal j,
        ((p.1.factorial : ℝ)⁻¹ * iteratedDeriv p.1 f x) *
          ((p.2.factorial : ℝ)⁻¹ * iteratedDeriv p.2 g x) := by
  rw [iteratedDeriv_mul hf hg, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.cast_choose ℝ hle]
  field_simp [Nat.factorial_ne_zero]

end SigmaModel.LowExpansionAux
