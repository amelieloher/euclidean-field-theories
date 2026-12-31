module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M2.Proofs.TaylorRules.PartB
public import YMFlow.M2.Proofs.TaylorRules.PartC
public import YMFlow.M2.Proofs.TaylorRules.PartD

/-!
# x.taylorrules

Parts (a) and (e) in `TaylorRules/AE.lean`, (b) in `TaylorRules/PartB.lean` (Faà di Bruno), (c) in
`TaylorRules/PartC.lean` (Leibniz over the splittings of the directions, the triangle inequality through
`pos j`, smooth series on slices), (d) in `TaylorRules/PartD.lean` (smooth parametric integrals on a tube,
dominated convergence). The hypothesis `Covariant.Stmt` is not used.
-/

public section

namespace YMFlow.M2.Proofs.TaylorRules

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M2.Covariant.Stmt) → _root_.YMFlow.M2.TaylorRules.Stmt N :=
  fun _ _ => ⟨partA, partB, partC, partD, partE⟩

end YMFlow.M2.Proofs.TaylorRules
