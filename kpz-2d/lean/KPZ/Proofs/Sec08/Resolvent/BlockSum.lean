module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities

/-!
# Summing the diagonal and off-diagonal form bounds

The finite sum of Schur bounds gives the bound on the entire
operator in Step 2 of the proof of Lemma 8.4.
-/

open scoped ENNReal BigOperators

namespace KPZ

private theorem resolvent_young_half (a b : ℝ≥0∞) :
    a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤ a / 2 + b / 2 := by
  have hh : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h (c : ℝ≥0∞) : (c ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = c := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simpa only [h, ENNReal.ofReal_ofNat] using
    ENNReal.young_inequality (a ^ (1 / 2 : ℝ)) (b ^ (1 / 2 : ℝ)) hh

private theorem resolvent_sum_halves {ι : Type*} [Fintype ι] (u : ι → ℝ≥0∞) :
    (∑ i, ∑ j, (u i / 2 + u j / 2)) = (Fintype.card ι : ℝ≥0∞) * ∑ i, u i := by
  have hu : (∑ i, u i / 2) * 2 = ∑ i, u i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.card_univ]
  rw [← mul_add, ← two_mul, mul_comm 2, hu]

public theorem resolvent_sum_block_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → ℝ≥0∞} {u : ι → ℝ≥0∞} {A B : ℝ≥0∞}
    (hdiag : ∀ i, M i i ≤ A * u i)
    (hoff : ∀ i j, i ≠ j → M i j ≤ B * u i ^ (1 / 2 : ℝ) * u j ^ (1 / 2 : ℝ)) :
    (∑ i, ∑ j, M i j) ≤ (A + (Fintype.card ι : ℝ≥0∞) * B) * ∑ i, u i := by
  have hpt (i j : ι) :
      M i j ≤ (if i = j then A * u i else 0) + B * (u i / 2 + u j / 2) := by
    by_cases h : i = j
    · subst j
      simpa only [ite_true, eq_self] using
        (hdiag i).trans (show A * u i ≤ A * u i + B * (u i / 2 + u i / 2) from le_self_add)
    · rw [ite_eq_right h, zero_add]
      refine (hoff i j h).trans ?_
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (resolvent_young_half (u i) (u j))
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then A * u i else 0) + B * (u i / 2 + u j / 2)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = _ := by
      have hh (i : ι) : (∑ j, if i = j then A * u i else 0) = A * u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · simp
      simp_rw [Finset.sum_add_distrib, hh, ← Finset.mul_sum]
      rw [add_mul]
      congr 1
      rw [resolvent_sum_halves]
      ac_rfl

public theorem resolvent_sum_block_uniform {ι : Type*} [Fintype ι]
    {M : ι → ι → ℝ≥0∞} {u : ι → ℝ≥0∞} {B : ℝ≥0∞}
    (hM : ∀ i j, M i j ≤ B * u i ^ (1 / 2 : ℝ) * u j ^ (1 / 2 : ℝ)) :
    (∑ i, ∑ j, M i j) ≤ ((Fintype.card ι : ℝ≥0∞) * B) * ∑ i, u i := by
  calc
    _ ≤ ∑ i, ∑ j, B * (u i / 2 + u j / 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (hM i j).trans (mul_assoc B _ _ ▸ mul_le_mul' le_rfl (resolvent_young_half (u i) (u j)))
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [resolvent_sum_halves]
      ac_rfl

end KPZ
