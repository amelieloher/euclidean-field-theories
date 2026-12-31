module

public import SigmaModel.Defs.Replace.Energy

/-! Weighted energy triangle inequality used in P2:L1366. -/

public section

namespace SigmaModel.Replace

open Compact

private theorem W_mono {lam s t : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hst : s ≤ t) :
    W lam s ≤ W lam t := by
  unfold W
  exact add_le_add (pow_le_pow_left₀ hs hst _)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst (by norm_num [p])) hlam)

theorem W_norm_add_le {V : Type*} [SeminormedAddCommGroup V] {lam : ℝ}
    (hlam : 0 ≤ lam) (a b : V) :
    W lam ‖a + b‖ ≤ 8 * (W lam ‖a‖ + W lam ‖b‖) := by
  let t := max ‖a‖ ‖b‖
  have ht : 0 ≤ t := (norm_nonneg a).trans (le_max_left _ _)
  have hab : ‖a + b‖ ≤ 2 * t := by
    linarith [norm_add_le a b, le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  have hpow : (2 : ℝ) ^ p ≤ 8 := by
    calc
      _ ≤ (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [p])
      _ = 8 := by norm_num
  have hscale : W lam (2*t) ≤ 8 * W lam t := by
    unfold W
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) ht]
    nlinarith [mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hlam (Real.rpow_nonneg ht p))]
  have ha : 0 ≤ W lam ‖a‖ := by unfold W; positivity
  have hb : 0 ≤ W lam ‖b‖ := by unfold W; positivity
  have hmax : W lam t ≤ W lam ‖a‖ + W lam ‖b‖ := by
    dsimp [t]
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  exact (W_mono hlam (norm_nonneg _) hab).trans
    (hscale.trans (mul_le_mul_of_nonneg_left hmax (by norm_num)))

theorem energy_nonneg {R : ℕ} [NeZero R] {lam : ℝ} (hlam : 0 ≤ lam)
    (v : Site R R → Amb 3) (A : Finset (Bond R)) : 0 ≤ energy lam v A := by
  unfold energy
  exact Finset.sum_nonneg fun e _ => by unfold W; positivity

theorem energy_le_univ {R : ℕ} [NeZero R] {lam : ℝ} (hlam : 0 ≤ lam)
    (v : Site R R → Amb 3) (A : Finset (Bond R)) :
    energy lam v A ≤ energy lam v Finset.univ := by
  unfold energy
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => by
    unfold W
    positivity

theorem energy_le_eight_add {R : ℕ} [NeZero R] {lam : ℝ} (hlam : 0 ≤ lam)
    (v w : Site R R → Amb 3) (A : Finset (Bond R)) :
    energy lam v A ≤ 8 * (energy lam w A + energy lam (v-w) Finset.univ) := by
  have hpoint (e : Bond R) : diff v e = diff w e + diff (v-w) e := by
    simp only [diff, Pi.sub_apply]
    abel
  calc
    _ ≤ 8 * (energy lam w A + energy lam (v-w) A) := by
      unfold energy
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => by
        rw [hpoint e]
        exact W_norm_add_le hlam _ _
    _ ≤ _ := by
      gcongr
      exact energy_le_univ hlam _ _

theorem energy_sub_swap {R : ℕ} [NeZero R] (lam : ℝ)
    (v w : Site R R → Amb 3) (A : Finset (Bond R)) :
    energy lam (v-w) A = energy lam (w-v) A := by
  unfold energy
  apply Finset.sum_congr rfl
  intro e _
  have h : diff (v-w) e = -diff (w-v) e := by
    simp only [diff, Pi.sub_apply]
    abel
  rw [h, norm_neg]

end SigmaModel.Replace
