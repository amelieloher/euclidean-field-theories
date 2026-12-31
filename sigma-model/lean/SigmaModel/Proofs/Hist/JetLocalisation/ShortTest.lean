module

public import SigmaModel.Statements.Hist.Log

/-!
# Locality of the literal short history test

The restriction identity in `HistoryJetLocalisation.Stmt`, P2:L2243–2247.
-/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem shortCollection_localRestriction (E : Set d.Word) (r : State X Y n)
    (M : ℝ) (s : ℕ) (I : Fin m → X ⊕ Y) (γ : d.Collection) :
    shortCollection d E r M s I
      (localRestriction d (Compact.neighbourhood (jetSites d I Finset.univ) s) γ) =
    shortCollection d E r M s I γ := by
  classical
  funext j
  simp only [shortCollection, localRestriction]
  cases h : γ j with
  | inl u => rfl
  | inr g =>
    by_cases hg : (g.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty
    · simp [hg]
    · simp [hg]

theorem shortInsertionTest_localRestriction (E : Set d.Word) (r : State X Y n)
    (M : ℝ) (s : ℕ) (I : Fin m → X ⊕ Y) (w : Fin m → Amb n) (γ : d.Collection) :
    shortInsertionTest d E r M s I w γ =
    shortInsertionTest d E r M s I w
      (localRestriction d (Compact.neighbourhood (jetSites d I Finset.univ) s) γ) := by
  unfold shortInsertionTest
  rw [shortCollection_localRestriction]

end SigmaModel.HistoryJetLocalisation
