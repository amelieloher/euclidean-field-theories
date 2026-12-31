module

public import SigmaModel.Statements.Entropy.Exterior

/-! Coordinate telescoping for EntropyExteriorProductRatio, P2:L5319–5324. -/

public section

namespace SigmaModel.EntropyExterior

theorem oscillation_of_update {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    (D : (∀ i, X i) → ℝ) (a : I → ℝ)
    (h : ∀ i z x y, |D (Function.update z i x) - D (Function.update z i y)| ≤ a i) :
    ∀ z t, |D z - D t| ≤ ∑ i, a i := by
  intro z t
  let p (s : Finset I) (i : I) := if i ∈ s then z i else t i
  have step (s : Finset I) : |D (p s) - D t| ≤ ∑ i ∈ s, a i := by
    induction s using Finset.induction_on with
    | empty => simp [p]
    | insert i s hi ih =>
      have hu : p (insert i s) = Function.update (p s) i (z i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [p]
        · simp [p, hj]
      have hv : Function.update (p s) i (t i) = p s := by
        funext j
        by_cases hj : j = i
        · subst j; simp [p, hi]
        · simp [hj]
      have hb := h i (p s) (z i) (t i)
      rw [← hu, hv] at hb
      rw [Finset.sum_insert hi]
      calc
        _ = |(D (p (insert i s)) - D (p s)) + (D (p s) - D t)| := by
          congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hb ih)
  simpa [p] using step Finset.univ

end SigmaModel.EntropyExterior
