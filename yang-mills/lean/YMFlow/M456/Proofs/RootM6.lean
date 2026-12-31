module

public import YMFlow.M456.Statements.Roots

/-!
# The root of M6: the energy in a cube (Theorem E, 01:194-200)

The root of M3 says that `51/121` is the two-loop number, so Theorem E in the θ-form applies at `θ = 51/121`,
where it is the printed theorem (`rootM6_of`).
-/

public section

namespace YMFlow.M456.Proofs.RootM6

/-- **Theorem E as printed**, in the modular form, from its θ-form and the value `51/121` of the two-loop number. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M456.TheoremE.Stmt N ε K) → (_root_.YMFlow.M3.Root.Stmt N ε K) →
      _root_.YMFlow.M456.RootM6.Stmt N ε K := by
  intro N ε K hT h3
  exact rootM6_of K hT h3

end YMFlow.M456.Proofs.RootM6
