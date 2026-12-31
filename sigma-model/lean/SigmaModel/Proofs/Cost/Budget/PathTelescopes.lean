module

public import SigmaModel.Statements.Cost.Budget

/-! The rotation path telescope, L5041 and L5081.
-/

public section

namespace SigmaModel

/-- `CostPathTelescopes.Stmt` (L5041, L5081). -/
theorem CostPathTelescopes.proof : CostPathTelescopes.Stmt := by
  intro n s B k A
  have key : ∀ (l : List ℕ) (A : Matrix (Fin n) (Fin n) ℝ), l ≠ [] →
      ((costPath s A l).map (fun v => v.2.2)).sum +
        (((costPath s A l).getLast?).map (fun v => v.2.1)).getD 0 = A := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons k ks ih =>
      intro A _
      cases ks with
      | nil => simp [costPath, FormCalc.verticalPart]
      | cons k' ks =>
        have h := ih (FormCalc.horizontalPart (s k) A) (List.cons_ne_nil _ _)
        have e : costPath s A (k :: k' :: ks) =
            (k, FormCalc.horizontalPart (s k) A, FormCalc.verticalPart (s k) A) ::
              costPath s (FormCalc.horizontalPart (s k) A) (k' :: ks) := rfl
        have hne : costPath s (FormCalc.horizontalPart (s k) A) (k' :: ks) ≠ [] :=
          List.cons_ne_nil _ _
        rw [e, List.map_cons, List.sum_cons, List.getLast?_cons_of_ne_nil hne, add_assoc, h]
        simp [FormCalc.verticalPart]
  refine key _ A ?_
  rw [costLevels]
  split_ifs <;> exact List.cons_ne_nil _ _

end SigmaModel
