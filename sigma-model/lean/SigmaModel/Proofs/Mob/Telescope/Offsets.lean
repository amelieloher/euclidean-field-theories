module

public import SigmaModel.Defs.Mob.Projection

/-! Offset decomposition for the chain rule in MobDerivativeTelescope, L5335. -/

public section

namespace SigmaModel.MobTelescope

/-- The parent offset is uniquely determined by its child label and within-child offset. -/
@[expose] def childEquiv {s d r : ℕ} [NeZero s] [NeZero d] [NeZero r] (hr : s * d = r) :
    MobOffset d × MobOffset s ≃ MobOffset r where
  toFun ax := mobChild ax.1 ax.2
  invFun x :=
    ((Fin.ofNat d (x.1.val / s), Fin.ofNat d (x.2.val / s)),
      (Fin.ofNat s x.1.val, Fin.ofNat s x.2.val))
  left_inv := by
    intro ⟨a, x⟩
    have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
    have h₁ : s * a.1.val + x.1.val < r := by
      rw [← hr]
      calc
        _ < s * a.1.val + s := Nat.add_lt_add_left x.1.isLt _
        _ = s * (a.1.val + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt a.1.isLt)
    have h₂ : s * a.2.val + x.2.val < r := by
      rw [← hr]
      calc
        _ < s * a.2.val + s := Nat.add_lt_add_left x.2.isLt _
        _ = s * (a.2.val + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt a.2.isLt)
    apply Prod.ext <;> apply Prod.ext <;> apply Fin.ext
    all_goals simp [mobChild, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂,
      Nat.mul_add_div hs, Nat.mod_eq_of_lt x.1.isLt,
      Nat.mod_eq_of_lt x.2.isLt, Nat.div_eq_of_lt x.1.isLt, Nat.div_eq_of_lt x.2.isLt]
  right_inv := by
    intro x
    have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
    have h₁ : x.1.val / s < d := (Nat.div_lt_iff_lt_mul hs).2
      (by simpa only [Nat.mul_comm d s, hr] using x.1.isLt)
    have h₂ : x.2.val / s < d := (Nat.div_lt_iff_lt_mul hs).2
      (by simpa only [Nat.mul_comm d s, hr] using x.2.isLt)
    apply Prod.ext <;> apply Fin.ext
    all_goals simp [mobChild, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, Nat.div_add_mod]

theorem childEquiv_apply {s d r : ℕ} [NeZero s] [NeZero d] [NeZero r]
    (hr : s * d = r) (a : MobOffset d) (x : MobOffset s) :
    childEquiv hr (a, x) = mobChild a x := rfl

theorem childEquiv_symm_apply {s d r : ℕ} [NeZero s] [NeZero d] [NeZero r]
    (hr : s * d = r) (x : MobOffset r) :
    (childEquiv hr).symm x =
      ((Fin.ofNat d (x.1.val / s), Fin.ofNat d (x.2.val / s)),
        (Fin.ofNat s x.1.val, Fin.ofNat s x.2.val)) := rfl

/-- The restriction to a child is the corresponding translated microscopic cell. -/
theorem child_cell {s d r t w n : ℕ} [NeZero s] [NeZero d] [NeZero r]
    (hr : s * d = r) (a : Site t w) (q : Config (Site t w) n)
    (u : MobOffset d) (x : MobOffset s) :
    mobCellSpins (s := r) a q (mobChild u x) =
      mobCellSpins (a + (((s * u.1.val : ℕ) : ZMod t), ((s * u.2.val : ℕ) : ZMod w))) q x := by
  have h₁ : s * u.1.val + x.1.val < r := by
    rw [← hr]
    calc
      _ < s * u.1.val + s := Nat.add_lt_add_left x.1.isLt _
      _ = s * (u.1.val + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt u.1.isLt)
  have h₂ : s * u.2.val + x.2.val < r := by
    rw [← hr]
    calc
      _ < s * u.2.val + s := Nat.add_lt_add_left x.2.isLt _
      _ = s * (u.2.val + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt u.2.isLt)
  simp [mobCellSpins, mobSite, mobChild, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂,
    add_assoc]

/-- Cardinalities for the chain-rule averaging weights. -/
theorem offset_card (s : ℕ) : Fintype.card (MobOffset s) = s ^ 2 := by
  simp [pow_two]

theorem level_factor {L : ℕ} {k j : ℕ} (hk : k ≤ j) :
    L ^ k * L ^ (j - k) = L ^ j := by
  rw [← pow_add, Nat.add_sub_of_le hk]

end SigmaModel.MobTelescope

