module

public import SigmaModel.Defs.Mob.Direction

/-! The direction recursion of L5297–L5300 reads only the strength prefix.
This is used in FieldValueApprox at L7947–L7952. -/

public section

namespace SigmaModel.FieldValueProof

theorem mobDirection_prefix {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ)
    {B S : ℕ → ℝ} (j : ℕ) (h : ∀ i ≤ j, B i = S i) :
    mobDirection (n := n) (L := L) ρ c B j = mobDirection (L := L) ρ c S j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · subst j
      funext q
      rw [mobDirection, mobDirection, dite_eq_left rfl, dite_eq_left rfl]
    · funext q
      rw [mobDirection, mobDirection, dite_eq_right hj, dite_eq_right hj]
      have he : costNextLevel B j = costNextLevel S j := by
        simp [costNextLevel, h j le_rfl]
      simp only [h j le_rfl]
      have hk : costNextLevel S j < j := by
        unfold costNextLevel
        exact Nat.sub_lt (Nat.pos_of_ne_zero hj) (by omega)
      generalize costNextLevel B j = l at *
      generalize costNextLevel S j = l' at *
      subst l'
      rw [ih l hk (fun i hi => h i (hi.trans hk.le))]

end SigmaModel.FieldValueProof
