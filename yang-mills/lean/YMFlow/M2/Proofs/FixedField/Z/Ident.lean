module

public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Taylor.Taylor30

/-!
# l.fixedfield, helper: the limit coefficient forms of the block average of `W_∞`

By l.flowseries (iv) the actions `W_∞` reproduce themselves: their block average has coefficient forms
`P_{j,l} = finCoeff (reproducedCoeff a_∞ W_∞ j) l`, which x.jetform (copied, `JF`) identifies with the jet
combination of the forms `D^lW_{∞,h}(1)`.
-/

public section

open YMFlow.Lib.Taylor (coupCoeff_zero coupCoeff_zero_left partCoeff)

namespace YMFlow.M2.Proofs.FixedField.Z

open YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The four coefficient forms used by l.fixedfield. -/
theorem limit_forms (hF : FlowSeries.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : PertFlow K q) :
    ∃ P : ℕ → (l : ℕ) → Form N l, IsBlockAverage K Fd.Winf P ∧
      (∀ es Xs, P 0 2 es Xs = actionForms Fd.Winf 0 2 es Xs) ∧
      (∀ es Xs, P 1 3 es Xs = actionForms Fd.Winf 0 3 es Xs) ∧
      (∀ es Xs, P 2 4 es Xs = actionForms Fd.Winf 0 4 es Xs) ∧
      (∀ es Xs, P 2 2 es Xs =
        actionForms Fd.Winf 1 2 es Xs + Fd.ainf 1 * actionForms Fd.Winf 0 2 es Xs) := by
  obtain ⟨P, hP, hrep⟩ := ((hF q hq Fd).2.2 Fd.Winf Fd.ainf Fd.isLimit).2.2.2.2
  have hJ : ∀ j, j ≤ 2 * q + 1 → ∀ (l : ℕ) es Xs,
      P j l es Xs = jetComb q Fd.ainf (actionForms Fd.Winf) j l es Xs := fun j hj l es Xs => by
    rw [hrep j hj l es Xs]; exact partCoeff q _ _ _ _ j l es Xs
  refine ⟨P, hP, fun es Xs => ?_, fun es Xs => ?_, fun es Xs => ?_, fun es Xs => ?_⟩
  · rw [hJ 0 (by omega)]; simp [jetComb, coupCoeff_zero]
  · rw [hJ 1 (by omega)]; simp [jetComb, coupCoeff_zero]
  · rw [hJ 2 (by omega)]; simp [jetComb, coupCoeff_zero]
  · rw [hJ 2 (by omega)]
    simp [jetComb, Finset.sum_range_succ, coupCoeff_zero, coupCoeff_zero_left q _ 1 le_rfl hq]

end YMFlow.M2.Proofs.FixedField.Z
