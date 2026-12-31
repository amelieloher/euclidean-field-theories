module

public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Proofs.Mob.Telescope.Window
public import SigmaModel.Proofs.Mob.Nested.Admission

/-! The direction uses only stiffnesses on its prefix, as in L5297–L5300 and L7954. -/

public section

namespace SigmaModel.FieldValueAnchor

/-- Agreement of the stiffness sequences through the cell level gives the same
ambient readout, including the selected levels. -/
theorem direction_prefix {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ)
    {B S : ℕ → ℝ} (k : ℕ) (h : ∀ i ≤ k, B i = S i) :
    mobDirection (n := n) (L := L) ρ c B k = mobDirection (n := n) (L := L) ρ c S k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    funext q
    rw [mobDirection, mobDirection]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [dite_eq_right hk]
      have he : costNextLevel B k = costNextLevel S k := by
        simp [costNextLevel, h k le_rfl]
      have hlt : costNextLevel B k < k := by
        unfold costNextLevel
        exact Nat.sub_lt (Nat.pos_of_ne_zero hk) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
      simp only [h k le_rfl]
      generalize costNextLevel B k = l at *
      generalize costNextLevel S k = l' at *
      subst l'
      rw [ih _ hlt (fun i hi => h i (hi.trans hlt.le))]

end SigmaModel.FieldValueAnchor
