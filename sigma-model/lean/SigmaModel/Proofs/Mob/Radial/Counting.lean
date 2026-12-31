module

public import SigmaModel.Statements.Spin.Errors

/-!
# Counting overlapping supports
The averaged divergence in L5227–L5235 uses a uniform bound on the multiplicity
of the translates of a local field and a uniform bound on its support size.
-/

public section

namespace SigmaModel.MobRadialBounds

/-- If each support has size at most `m` and each label occurs at most `m` times,
the sum of squared multiplicities is at most `m²` times the number of supports. -/
theorem overlap_square_sum {ι G : Type*} [Fintype G] [DecidableEq G]
    (s : Finset ι) (S : ι → Finset G) (m : ℕ)
    (hS : ∀ i ∈ s, (S i).card ≤ m)
    (hcount : ∀ y : G, (s.filter fun i => y ∈ S i).card ≤ m) :
    ∑ y : G, ((s.filter fun i => y ∈ S i).card : ℝ) ^ 2 ≤
      (s.card : ℝ) * (m : ℝ) ^ 2 := by
  classical
  have hsum : ∑ y : G, ((s.filter fun i => y ∈ S i).card : ℝ) ≤ s.card * (m : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i ∈ s, ((S i).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ _i ∈ s, (m : ℝ) :=
        Finset.sum_le_sum fun i hi => by exact_mod_cast hS i hi
      _ = _ := by simp
  calc
    _ ≤ ∑ y : G, (m : ℝ) * ((s.filter fun i => y ∈ S i).card : ℝ) := by
      apply Finset.sum_le_sum
      intro y hy
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y) (by positivity)
    _ ≤ (m : ℝ) * (s.card * (m : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end SigmaModel.MobRadialBounds
