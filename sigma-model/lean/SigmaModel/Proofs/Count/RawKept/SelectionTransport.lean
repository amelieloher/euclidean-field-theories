module

public import SigmaModel.Defs.Exp.Selections

/-! Transfer of common geometric selection data, used in L7073–L7092. -/

public section

namespace SigmaModel.CountRawKept

/-- Substitute common period, radius and selection data into a proposition. -/
theorem selection_pullback {n : ℕ} {G Λ : Type} [AddCommGroup G]
    {T T' : Periods G} {u u' : ℝ} {S S' : Selections ℂ n G Λ}
    (hT : T = T') (hu : u = u') (hS : S' = S)
    (P : Periods G → ℝ → Selections ℂ n G Λ → Prop)
    (h : P T' u' S') : P T u S := by
  subst T'
  subst u'
  subst S'
  exact h

/-- The masked member difference is bounded by the unmasked weight difference. -/
theorem member_difference {n : ℕ} {G Λ : Type} [AddCommGroup G]
    (S : Selections ℂ n G Λ) (T : Periods G) (u : ℝ)
    (w : Finset Λ → Config G n → ℂ) (C : Finset Λ) (q : Config G n)
    (τ : ℝ) (hτ : 0 ≤ τ) (h : ‖S.weight C q - w C q‖ ≤ τ) :
    ‖S.member T u C q - ({S with weight := w}).member T u C q‖ ≤ τ := by
  let S' := {S with weight := w}
  change ‖S.member T u C q - S'.member T u C q‖ ≤ τ
  unfold Selections.member
  by_cases ht : S.test T u q C
  · have ht' : S'.test T u q C := ht
    rw [ite_eq_left ht, ite_eq_left ht']
    exact h
  · have ht' : ¬ S'.test T u q C := ht
    rw [ite_eq_right ht, ite_eq_right ht', sub_self, norm_zero]
    exact hτ

end SigmaModel.CountRawKept
