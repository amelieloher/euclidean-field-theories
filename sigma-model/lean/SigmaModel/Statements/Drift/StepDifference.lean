module

public import SigmaModel.Statements.Step.Formal

/-!
# u.s67.step-difference and p.drift.map, L2412–2422 and L6845–6857

This is the iteration of the two triangular inequalities. The comparison of
two formal steps is `FormalBoxWithComparison` (part Step).
-/

@[expose] public section

namespace SigmaModel

/-- u.s67.step-difference, L6855–6857, and p.drift.map, L2420–2422.
`E i j` is the nonnegative error in coefficient j at depth i.
Both `a` and `r` are strictly below the claimed rate `ρ`. The
forcing at depth i enters before the next coefficient update. -/
def DriftTriangularDecay.Stmt : Prop :=
  ∀ (m : ℕ) (A B a r ρ : ℝ),
    0 ≤ A → 0 ≤ B → 0 ≤ a → 0 ≤ r → a < ρ → r < ρ → ρ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℕ → Fin m → ℝ,
      (∀ i j, 0 ≤ E i j) → (∀ j, E 0 j ≤ B) →
      (∀ i j, E (i + 1) j ≤ a * E i j +
        A * (r ^ i + ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), E i k)) →
      ∀ i j, E i j ≤ C * ρ ^ i

end SigmaModel


