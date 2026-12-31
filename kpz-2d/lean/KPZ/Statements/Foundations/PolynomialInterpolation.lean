module

public import KPZ.Defs.WeakExpansion

/-! Finite interpolation of coefficients in the weak-coordinate proofs. -/

@[expose] public noncomputable section

namespace KPZ.Foundations

/-- Coefficient bounds from distinct scaled evaluations, as in Step 3 of the proof of Theorem 6.4
and Step 3 of the proof of Lemma 6.10.
The two consumers use respectively the positive grid and the grid starting at zero.
The module identity applies to real numbers and signed measures. The row bound
is used with the corresponding triangle inequality. -/
def ExpansionCoefficientInterpolation.Stmt : Prop :=
  ∀ (k : ℕ) (x : Fin (k+1) → ℝ), Function.Injective x →
    ∃ (B : Fin (k+1) → Fin (k+1) → ℝ) (C : ℝ), 0 < C ∧
      (∀ j, ∑ i, |B j i| ≤ C) ∧
      ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (a : ℕ → E) (h : ℝ), 0 < h →
        ∀ j : Fin (k+1), h ^ (j : ℕ) • a j =
          ∑ i, B j i • expansionPolynomial k (h * x i) a

end KPZ.Foundations
