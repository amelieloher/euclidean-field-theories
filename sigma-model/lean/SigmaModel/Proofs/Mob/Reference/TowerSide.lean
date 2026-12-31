module

public import SigmaModel.Defs.Step.Prefix

/-! The rectangular side comparison used for the margin at L5149–L5150. -/

public section

namespace SigmaModel.MobReferenceProof

/-- Dividing the microscopic side by the scale gives the side at level i. -/
theorem towerSide_div {L : ℕ} [NeZero L] (t k i : ℕ) (hi : i ≤ k) :
    (towerSide L t k 0 : ℝ) / (L : ℝ)^i = (L : ℝ)^(k-i)*t := by
  rw [towerSide, Nat.sub_zero]
  push_cast
  have hL : (L : ℝ)^i ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  rw [div_eq_iff hL, mul_right_comm, ← pow_add, Nat.sub_add_cancel hi]

end SigmaModel.MobReferenceProof
