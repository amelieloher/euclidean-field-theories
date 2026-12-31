module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Dyadic sums for the Green difference bounds

At L2578–L2584 the differentiated Green coefficients are summed over dyadic
scales. The exponent of integration by parts is strictly larger than the
order of the lattice difference.
-/

public section

open scoped BigOperators

namespace SigmaModel.Bg.GreenBounds

private theorem pow_two_pos (j : ℕ) : 0 < (2 : ℝ) ^ j := by positivity

private theorem pow_two_pow (j k : ℕ) : ((2 : ℝ) ^ j) ^ k = ((2 : ℝ) ^ k) ^ j := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem one_half_pow_eq (j : ℕ) : (1 / 2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ := by
  rw [one_div, inv_pow]

theorem sum_geometric_prefix_le (b : ℝ) (hb : 2 ≤ b) (n : ℕ) :
    (∑ j ∈ Finset.range n, b ^ j) ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left hb
      (pow_nonneg (by linarith : 0 ≤ b) n)]

theorem exists_dyadic_upper (r : ℝ) (hr : 1 ≤ r) :
    ∃ n : ℕ, r ≤ (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n ≤ 2 * r ∧
      ∀ j < n, (2 : ℝ) ^ j < r := by
  classical
  have hex : ∃ n : ℕ, r ≤ (2 : ℝ) ^ n :=
    (pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  have h : r ≤ (2 : ℝ) ^ Nat.find hex := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, (2 : ℝ) ^ j < r :=
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  generalize Nat.find hex = n at h hmin
  refine ⟨n, h, ?_, hmin⟩
  cases n with
  | zero => simpa using (show (1 : ℝ) ≤ 2 * r by linarith)
  | succ n =>
    rw [pow_succ]
    linarith only [hmin n (Nat.lt_succ_self n)]

theorem dyadic_tail_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (∑' j : ℕ, ((1 / 2 : ℝ) ^ (n + j)) ^ k) ≤ 2 * ((1 / 2 : ℝ) ^ n) ^ k := by
  have hbase : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hk
  have hgeom := tsum_geometric_of_lt_one
    (show 0 ≤ (1 / 2 : ℝ) ^ k by positivity) (show (1 / 2 : ℝ) ^ k < 1 by linarith)
  have hpow (j : ℕ) : (((1 / 2 : ℝ) ^ j) ^ k) = (((1 / 2 : ℝ) ^ k) ^ j) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp_rw [pow_add, mul_pow, hpow _]
  rw [← hpow n]
  rw [tsum_mul_left, hgeom]
  have hh : 1 / (1 - (1 / 2 : ℝ) ^ k) ≤ 2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith only [hbase]
  rw [mul_comm 2]
  simpa only [one_div] using mul_le_mul_of_nonneg_left hh
    (show 0 ≤ ((1 / 2 : ℝ) ^ n) ^ k by positivity)

/-- The large-scale sum after integration by parts. -/
theorem dyadic_scaled_head (k N : ℕ) (hkN : k < N) (r : ℝ) (hr : 0 < r)
    (n : ℕ) (hn : (2 : ℝ) ^ n ≤ 2 * r) :
    (∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j) ^ k / (((1 / 2 : ℝ) ^ j) * r) ^ N) ≤
      (2 : ℝ) ^ (N - k) / r ^ k := by
  have he (j : ℕ) : ((1 / 2 : ℝ) ^ j) ^ k / (((1 / 2 : ℝ) ^ j) * r) ^ N =
      ((2 : ℝ) ^ (N - k)) ^ j / r ^ N := by
    rw [one_half_pow_eq, mul_pow, inv_pow, inv_pow, pow_two_pow (N - k) j]
    have h := Nat.sub_add_cancel hkN.le
    field_simp [ne_of_gt (pow_two_pos j), hr.ne']
    nth_rw 1 [← h]
    simp only [pow_add, mul_comm]
  simp_rw [he, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hb : (2 : ℝ) ≤ (2 : ℝ) ^ (N - k) := by
    have h : 1 ≤ N - k := by omega
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
  refine (div_le_div_of_nonneg_right (sum_geometric_prefix_le _ hb n) (by positivity)).trans ?_
  rw [pow_two_pow (N - k) n]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn _)
    (by positivity)).trans ?_
  rw [mul_pow]
  change _ ≤ (2 : ℝ) ^ (N - k) / r ^ k
  rw [div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)]
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkN.le]

/-- The small-scale sum where the undifferentiated integral bound suffices. -/
theorem dyadic_scaled_tail (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r)
    (n : ℕ) (hn : r ≤ (2 : ℝ) ^ n) :
    (∑' j : ℕ, ((1 / 2 : ℝ) ^ (n + j)) ^ k) ≤ 2 / r ^ k := by
  refine (dyadic_tail_le k hk n).trans ?_
  rw [one_half_pow_eq, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hr _)
    (pow_le_pow_left₀ hr.le hn _)

theorem summable_dyadic_pow (k : ℕ) (hk : 1 ≤ k) :
    Summable (fun j : ℕ => ((1 / 2 : ℝ) ^ j) ^ k) := by
  have hb : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) hk
  refine (summable_geometric_of_lt_one (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)
    (by linarith)).congr fun j => ?_
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Summing the annular majorants retains the inverse power of the spatial radius. -/
theorem dyadic_decay_sum (k N : ℕ) (hk : 1 ≤ k) (hkN : k < N) (R : ℝ) (hR : 0 ≤ R) :
    (∑' j : ℕ, ((1 / 2 : ℝ) ^ j) ^ k / (1 + (1 / 2 : ℝ) ^ j * R) ^ N) ≤
      ((2 : ℝ) ^ (N - k) + 2) / (1 + R) ^ k := by
  let f (j : ℕ) := ((1 / 2 : ℝ) ^ j) ^ k / (1 + (1 / 2 : ℝ) ^ j * R) ^ N
  have hle (j : ℕ) : f j ≤ ((1 / 2 : ℝ) ^ j) ^ k := by
    apply div_le_self (by positivity)
    exact one_le_pow₀ (by linarith only
      [show 0 ≤ (1 / 2 : ℝ) ^ j * R by positivity])
  have hf : Summable f := (summable_dyadic_pow k hk).of_nonneg_of_le (fun _ => by positivity) hle
  obtain ⟨n, hn, hn', _⟩ := exists_dyadic_upper (1 + R) (by linarith)
  change ∑' j, f j ≤ _
  rw [← hf.sum_add_tsum_nat_add n, add_div]
  apply add_le_add
  · refine (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range n) => ?_)).trans
      (dyadic_scaled_head k N hkN _ (by positivity) n hn')
    have hb : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by nlinarith only [hb]) _)
  · simp_rw [Nat.add_comm _ n]
    refine (Summable.tsum_le_tsum (fun j => hle (n + j)) ?_ ?_).trans
      (dyadic_scaled_tail k hk _ (by positivity) n hn)
    · simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hf
    · simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr (summable_dyadic_pow k hk)

end SigmaModel.Bg.GreenBounds
