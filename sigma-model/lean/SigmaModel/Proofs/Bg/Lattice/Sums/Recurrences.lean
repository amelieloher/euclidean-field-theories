module

public import SigmaModel.Statements.Bg.Lattice.DiscreteGronwall
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Backward recurrence estimates

`DiscreteGronwall` formalizes the backward estimates at L4260–L4267,
L4283–L4289, L4661–L4666 and L4679–L4682. `BackwardsAffine` gives
the constant-coefficient iteration of L4648 and L4653–L4664.

-/

public section

open scoped BigOperators

namespace SigmaModel.Bg

theorem DiscreteGronwall.proof : DiscreteGronwall.Stmt := by
  intro N a c x ha hc hx i k hik hk
  let S := fun j => ∑ l ∈ Finset.Ico j N, c l
  let Y := fun j => a + ∑ l ∈ Finset.Ico j N, c l * x (l + 1)
  have hY : ∀ j ≤ N, Y j ≤ a * Real.exp (S j) := by
    intro j hj
    refine Nat.decreasingInduction (motive := fun j _ => Y j ≤ a * Real.exp (S j)) ?_ ?_ hj
    · intro j hj ih
      have hrec : Y j = Y (j + 1) + c j * x (j + 1) := by
        simp only [Y, Finset.sum_eq_sum_Ico_succ_bot hj]
        ring
      have hsum : S j = c j + S (j + 1) := Finset.sum_eq_sum_Ico_succ_bot hj c
      have h := hc j hj
      calc
        Y j ≤ Y (j + 1) + c j * (a * Real.exp (S (j + 1))) := by
          rw [hrec]
          gcongr
          exact (hx _ hj).trans ih
        _ ≤ a * Real.exp (S j) := by
          rw [hsum, Real.exp_add]
          have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c j))
            (mul_nonneg ha (Real.exp_pos (S (j + 1))).le)
          nlinarith only [ih, he]
    · simp [Y, S]
  have hs : S k ≤ S i := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left hik) fun j hj _ => hc j (Finset.mem_Ico.mp hj).2
  exact (hx k hk).trans ((hY k hk).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) ha))

theorem BackwardsAffine.proof : BackwardsAffine.Stmt := by
  intro N q b x hq hx i hi
  refine Nat.decreasingInduction
    (motive := fun i _ => x i ≤ q ^ (N - i) * x N +
      ∑ j ∈ Finset.Ico i N, q ^ (j - i) * b j) ?_ ?_ hi
  · intro i hi ih
    refine (hx i hi).trans ?_
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    have hN : N - i = (N - (i + 1)) + 1 := by omega
    simp only [hN, pow_succ, Nat.sub_self, pow_zero, one_mul]
    have hs : (∑ j ∈ Finset.Ico (i + 1) N, q ^ (j - i) * b j) =
        q * ∑ j ∈ Finset.Ico (i + 1) N, q ^ (j - (i + 1)) * b j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_Ico.mp hj).1
      have : j - i = (j - (i + 1)) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hs]
    have h := mul_le_mul_of_nonneg_left ih hq
    linarith only [h]
  · simp

end SigmaModel.Bg
