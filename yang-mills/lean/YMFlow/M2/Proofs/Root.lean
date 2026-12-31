module

public import YMFlow.M2.Statements.Main

/-!
# The root of M2

`YMFlow.M2.Root.Stmt` from the statements of its nodes, by the composer `YMFlow.root_of_nodes`
(Statements/Common.lean): p.perturbative gives the two-loop number, and c.exit, Theorems A, B, C (its
root form), Corollary c.clock and Theorem F give the modular target for every two-loop number.
-/

public section

namespace YMFlow.M2.Proofs.Root

/-- **The root of M2**, composed by `root_of_nodes` from its nodes (Theorem C through its root form). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.Exit.Stmt N ε K) →
    (_root_.YMFlow.M2.TheoremA.Stmt N ε K) → (_root_.YMFlow.M2.TheoremB.Stmt N ε K) →
    (_root_.YMFlow.M2.TheoremC.Stmt N ε K) → (_root_.YMFlow.M2.Clock.Stmt N ε K) →
    (_root_.YMFlow.M2.TheoremF.Stmt N ε K) → _root_.YMFlow.M2.Root.Stmt N ε K :=
  fun _ _ K hP hX hA hB hC hK hF => _root_.YMFlow.root_of_nodes K hP hX hA hB hC.2 hK hF

end YMFlow.M2.Proofs.Root
