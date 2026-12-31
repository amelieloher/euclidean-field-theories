module

public import SigmaModel.Defs.Cluster.Screening
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale sums for ScreenHoleLabelEnergy

L5875–L5881. Geometric decay between the retained levels absorbs the logarithmic
increase toward small scales. The single-site logarithm is bounded by h times
the logarithm at h.
-/

public section

namespace SigmaModel.ScreenHoleLabelEnergy

theorem log_scale {L : ℕ} (hL : 2 ≤ L) (J i : ℕ) (hi : i ≤ J) :
    screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) = 1 + ((J - i : ℕ) : ℝ) * Real.log L := by
  have hl₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have eqn : ((L ^ J : ℕ) : ℝ) / (L : ℝ) ^ i = (L : ℝ) ^ (J - i) := by
    push_cast
    rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hi]
  rw [screenLog, eqn, Real.log_pow, max_eq_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hl₁))]

theorem log_difference {L J i j : ℕ} (hL : 2 ≤ L) (hij : i ≤ j) (hj : j ≤ J) :
    screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) =
      screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) + ((j - i : ℕ) : ℝ) * Real.log L := by
  rw [log_scale hL J i (hij.trans hj), log_scale hL J j hj,
    show J - i = (J - j) + (j - i) by omega, Nat.cast_add]
  ring

theorem log_one_le {L J j : ℕ} (hL : 2 ≤ L) (hj : j ≤ J) :
    screenLog (L ^ J : ℕ) 1 ≤ (L : ℝ) ^ j * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) := by
  have hl₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  let b := screenLog (L ^ J : ℕ) ((L : ℝ) ^ j)
  have hb : 1 ≤ b := le_add_of_nonneg_right (le_max_left _ _)
  have hlog : Real.log (L : ℝ) ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hpow := one_add_mul_le_pow (a := (L : ℝ) - 1) (by linarith) j
  rw [show 1 + ((L : ℝ) - 1) = L by ring] at hpow
  have hdiff := log_difference hL (i := 0) (by omega) hj
  simp only [pow_zero, Nat.sub_zero] at hdiff
  rw [hdiff]
  calc
    _ ≤ b + (j : ℝ) * ((L : ℝ) - 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)) b
    _ ≤ (1 + (j : ℝ) * ((L : ℝ) - 1)) * b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb)
        (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hl₁))]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by linarith)

private theorem geom_le {c : ℝ} (hc : 0 ≤ c) (hc₁ : c < 1) (j : ℕ) :
    ∑ i ∈ Finset.range j, c ^ (j - i) ≤ (1 - c)⁻¹ := by
  rw [← Finset.sum_range_reflect]
  have hs : (∑ i ∈ Finset.range j, c ^ i) ≤ (1 - c)⁻¹ := by
    have h := geom_sum_mul c j
    have hp : 0 ≤ c ^ j := pow_nonneg hc _
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr hc₁)).2
    nlinarith
  refine (Finset.sum_le_sum fun i hi => ?_).trans hs
  have hi' := Finset.mem_range.mp hi
  rw [show j - (j - 1 - i) = i + 1 by omega, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg hc _) hc₁.le

theorem lower_weights (j : ℕ) : ∑ i ∈ Finset.range j, (3 / 4 : ℝ) ^ (j - i) ≤ 4 := by
  exact (geom_le (c := 3 / 4) (by norm_num) (by norm_num) j).trans_eq (by norm_num)

theorem lower_ratios {L J j : ℕ} (hL : 2 ≤ L) (hj : j ≤ J) :
    ∑ i ∈ Finset.range j,
      (screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) * (L : ℝ) ^ i) / (3 / 4 : ℝ) ^ (j - i) ≤
      6 * (1 + 4 * Real.log L) * screenLog (L ^ J : ℕ) ((L : ℝ) ^ j) * (L : ℝ) ^ j := by
  have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hl : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by linarith)
  let b := screenLog (L ^ J : ℕ) ((L : ℝ) ^ j)
  have hb : 1 ≤ b := le_add_of_nonneg_right (le_max_left _ _)
  let C := (1 + 4 * Real.log L) * b * (L : ℝ) ^ j
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (i) (hi : i ∈ Finset.range j) :
      screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) * (L : ℝ) ^ i / (3 / 4 : ℝ) ^ (j - i) ≤
        C * (5 / 6 : ℝ) ^ (j - i) := by
    have hij := (Finset.mem_range.mp hi).le
    let m := j - i
    have hlog : screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) ≤
        (1 + 4 * Real.log L) * b * (5 / 4 : ℝ) ^ m := by
      rw [log_difference hL hij hj]
      have hp : 1 + (m : ℝ) * (1 / 4) ≤ (5 / 4 : ℝ) ^ m := by
        convert one_add_mul_le_pow (a := (1 / 4 : ℝ)) (by norm_num) m using 2
        norm_num
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      calc
        _ ≤ (1 + 4 * Real.log L) * b * (1 + (m : ℝ) * (1 / 4)) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hb) hl,
            mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hm hl), mul_nonneg hm (zero_le_one.trans hb)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have hpow : (L : ℝ) ^ i ≤ (L : ℝ) ^ j * (1 / 2 : ℝ) ^ m := by
      have he : (L : ℝ) ^ j = (L : ℝ) ^ i * (L : ℝ) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hij]
      rw [he, mul_assoc, ← mul_pow]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ ((L : ℝ) * (1 / 2)) ^ m)
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ ((1 + 4 * Real.log L) * b * (5 / 4 : ℝ) ^ m) *
          ((L : ℝ) ^ j * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul hlog hpow (by positivity) (by positivity)
      _ = C * (5 / 6 : ℝ) ^ (j - i) * (3 / 4 : ℝ) ^ (j - i) := by
        change _ = C * (5 / 6 : ℝ) ^ m * (3 / 4 : ℝ) ^ m
        rw [mul_assoc C, ← mul_pow, show (5 / 6 : ℝ) * (3 / 4) = 5 / 4 * (1 / 2) by norm_num,
          mul_pow]
        dsimp [C]
        ring
  calc
    _ ≤ ∑ i ∈ Finset.range j, C * (5 / 6 : ℝ) ^ (j - i) := Finset.sum_le_sum hterm
    _ = C * ∑ i ∈ Finset.range j, (5 / 6 : ℝ) ^ (j - i) := (Finset.mul_sum ..).symm
    _ ≤ C * 6 := mul_le_mul_of_nonneg_left
      ((geom_le (c := 5 / 6) (by norm_num) (by norm_num) j).trans_eq (by norm_num)) hC
    _ = _ := by dsimp [C]; ring

end SigmaModel.ScreenHoleLabelEnergy
