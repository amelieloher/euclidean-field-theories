module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Finset.Card

/-!
A bound for one-site changes controls changes on a finite set of sites; used for
GapConditionalDensity (P2:L5778).
-/

public section

namespace SigmaModel.GapConditionalDensity

/-- If each one-site change of `H` is at most `C`, then two configurations which agree
outside `T` have values within `C * T.card`. -/
theorem abs_sub_le_card {I X : Type*} [DecidableEq I] (H : (I → X) → ℝ) (C : ℝ)
    (h : ∀ q x u, |H (Function.update q x u) - H q| ≤ C)
    (T : Finset I) (q q' : I → X) (hq : ∀ x ∉ T, q x = q' x) :
    |H q - H q'| ≤ C * T.card := by
  induction T using Finset.induction generalizing q with
  | empty =>
    have : q = q' := funext fun x => hq x (Finset.notMem_empty _)
    simp [this]
  | insert a T ha ih =>
    have h1 := h q a (q' a)
    have h2 := ih (Function.update q a (q' a)) (fun x hx => by
      by_cases hxa : x = a
      · subst hxa
        simp
      · rw [Function.update_of_ne hxa]
        exact hq x (by simp [hxa, hx]))
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end SigmaModel.GapConditionalDensity
