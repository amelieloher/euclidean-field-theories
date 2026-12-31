module

public import YMFlow.M456.Statements.Roots

/-!
# The root of M5: Theorem D as printed (01:176-182)

Theorem D in the θ-form (`TheoremD.Stmt`) is read at the two-loop number `51/121` given by the root of M3; the
composer `rootM5_of` identifies the exit data and the conclusion with the printed ones.
-/

public section

namespace YMFlow.M456.Proofs.RootM5

/-- **The root of M5** from Theorem D in the θ-form and the root of M3. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M456.TheoremD.Stmt N ε K) → (_root_.YMFlow.M3.Root.Stmt N ε K) →
      _root_.YMFlow.M456.RootM5.Stmt N ε K :=
  fun _ _ K hT h3 => _root_.YMFlow.M456.rootM5_of K hT h3

end YMFlow.M456.Proofs.RootM5
