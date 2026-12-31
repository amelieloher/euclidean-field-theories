module

public import SigmaModel.Proofs.Tools.GramNorm.Gram
import Mathlib.Tactic.Ring

/-!
Coefficientwise calculus for formal series through an arbitrary order (L1904–L1933, L1962).
Use the uniform versions with order seven for the step, or the convolution bound when the
coefficient budgets depend on order. The existing order-seven predicate is
`FormalBoundsEstimates.TruncatedNormLe` in CoefficientNorm.lean.
-/

public section

namespace SigmaModel.Tools

open FormalBoundsEstimates

variable {X X' : Type} {ω : Leg X X' → ℝ} {d : ℕ}

/-- Real scalar multiplication costs the absolute value of the scalar at every order. -/
theorem formalNormLe_smul {F : Formal X X'} {N : ℝ}
    (hF : ∀ j ≤ d, (PowerSeries.coeff j F).NormLe ω N) (c : ℝ) :
    ∀ j ≤ d, (PowerSeries.coeff j (c • F)).NormLe ω (|c| * N) := by
  intro j hj
  rw [PowerSeries.coeff_smul]
  exact Tools.normLe_smul (hF j hj) c

/-- A summable family of bounds gives absolute sums through order d and the sum budget. -/
theorem formalNormLe_formalSum {ι : Type*} {F : ι → Formal X X'} {b : ι → ℝ}
    (hω : ∀ a, 0 < ω a)
    (hF : ∀ i, ∀ j ≤ d, (PowerSeries.coeff j (F i)).NormLe ω (b i)) (hb : Summable b) :
    Formal.SummableThrough d F ∧
      ∀ j ≤ d, (PowerSeries.coeff j (formalSum F)).NormLe ω (∑' i, b i) := by
  constructor
  · intro j hj
    exact (Tools.normLe_gramSum hω (fun i => hF i j hj) hb).1
  · intro j hj
    rw [formalSum, PowerSeries.coeff_mk]
    exact (Tools.normLe_gramSum hω (fun i => hF i j hj) hb).2

end SigmaModel.Tools
