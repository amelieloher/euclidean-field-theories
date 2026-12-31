module

public import SigmaModel.Defs.Step.FormalEval
import Mathlib.Algebra.MvPolynomial.Eval

/-! Evaluation of the finite retained Gram polynomials at L2038–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical

/-- The coefficient-series evaluation of a polynomial is its usual evaluation. -/
theorem eval_polynomial {X X' : Type} {n : ℕ}
    (p : MvPolynomial (Sym2 (Leg X X')) ℝ) (φ : Leg X X' → Amb n) :
    Gram.eval (p : Gram X X') φ = p.eval (letterEval φ) := by
  unfold Gram.eval
  rw [tsum_eq_sum (s := p.support)]
  · rw [MvPolynomial.eval_eq]
    simp [MvPolynomial.coeff_coe, Finsupp.prod]
  · intro m hm
    have h : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    simp [MvPolynomial.coeff_coe, h]

end SigmaModel.WindowRetained
