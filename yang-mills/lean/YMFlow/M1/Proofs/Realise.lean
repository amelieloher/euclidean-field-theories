module

public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Realise.Step
public import YMFlow.M1.Proofs.Realise.Local

/-!
# Statement 5.1 (Realise): proof

(i) is `Realise.Local` (Axiom a.average(i) by induction on the level), (ii) is `Realise.Step`
(the symmetry of the one-step kernel and induction on the level), (iii) is Statement 2.15(b).
-/

public section

namespace YMFlow.M1.Realise

theorem local_stmt {N : ℕ} {ε : ℝ} (K : Construction N ε) : YMFlow.Realise.LocalStmt K := by
  refine ⟨fun j => ?_, fun F j h e x x' hag => ?_⟩
  · have := sum_bound K j
    omega
  · exact local_aux F j h e _ x x' (fun z hz => hz) hag

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Joint.Stmt N ε K) → (_root_.YMFlow.Hinv.Stmt N ε K) →
    _root_.YMFlow.Realise.Stmt N ε K := by
  intro N ε K ⟨⟨hl, hr, hi⟩, _, _⟩ _ hH
  refine ⟨local_stmt K, kernelFrom0_sym hl hr hi, fun F m hm Θ => ?_⟩
  obtain ⟨_, hlaw, _, hE⟩ := hH.2 F m hm
  exact ⟨hlaw Θ, fun V => hE Θ V⟩

end YMFlow.M1.Realise
