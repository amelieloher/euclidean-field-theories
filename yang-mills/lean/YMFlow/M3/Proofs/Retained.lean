module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Proofs.Retained.Asm

/-!
# x.retained

The retained vertices of the joint space at `ϑ = 1` are the vertices of the coarse lattice. In the proof, the assembly
is `ids_of` in `Retained/Asm.lean`, the absolute convergence of the sums and the passage to the statement `stmt_of_ids` in
`Retained/Reduce.lean`.
-/

public section

namespace YMFlow.M3.Proofs.Retained

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Joint.Stmt N ε K) →
    (_root_.YMFlow.M3.Graphs.Stmt N ε K) → (_root_.YMFlow.M3.Reproduction.Stmt N ε K) → (_root_.YMFlow.M2.CriticalField.Stmt N ε K) →
    (_root_.YMFlow.M2.Image.Stmt N ε K) → (_root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) →
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧ _root_.YMFlow.Facts.Haar.ChartStmt N) →
    _root_.YMFlow.M3.Retained.Stmt N ε K :=
  fun _ _ _ hJ _ hR hC hI hL _ => stmt_of_ids hJ fun _ hq Fd _ hX _ hV H => ids_of hJ hR hC hI hL hq Fd hX hV H

end YMFlow.M3.Proofs.Retained
