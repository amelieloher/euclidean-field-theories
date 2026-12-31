module

public import Phi44.Proofs.S1314.Cubic.DyadicSums
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# Rate and tail estimates for the discrete Gaussian integral

The band of momentum pairs is partitioned by the integer logarithm of
its maximum momentum. The bounds apply to any nonnegative summand
dominated by the three covariance factors and the rate denominator.
-/

open Finset

namespace Phi44.Proofs

@[expose] public def cubicPairRadius {N : ℕ} [NeZero N] (p q : TorusSite N) : ℕ :=
  max (cubicLegRadius p) (max (cubicLegRadius q) (cubicLegRadius (-p - q)))

@[expose] public noncomputable def cubicGridWeight {N : ℕ} [NeZero N]
    (S : TorusSite N → ℝ) (u : ℝ) (p q : TorusSite N) : ℝ :=
  (S p)⁻¹ * (S q)⁻¹ * (S (-p - q))⁻¹ / (u + S p + S q + S (-p - q)) ^ 2

private theorem cubic_bounded_grid_shell {N : ℕ} [NeZero N] {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (S : TorusSite N → ℝ) (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (F : TorusSite N → TorusSite N → ℝ) (hF : ∀ p q, F p q ≤ cubicGridWeight S u p q)
    (k : ℕ) :
    (∑ p, ∑ q, if Nat.log 2 (cubicPairRadius p q) = k then F p q else 0) / (N : ℝ) ^ 8 ≤
      48000000 / a ^ 3 * (((2 : ℝ) ^ k) / N) ^ 2 /
        (u + a * (((2 : ℝ) ^ k) / 2) ^ 2 / (N : ℝ) ^ 2) ^ 2 := by
  classical
  let r : ℕ := 2 ^ k
  let B := univ.filter fun p : TorusSite N => cubicGridRadius p ≤ 2 * r
  let H (p q : TorusSite N) : ℝ := if r ≤ cubicPairRadius p q ∧ cubicPairRadius p q ≤ 2 * r then
    cubicGridWeight S u p q else 0
  have hsp p : 0 ≤ S p := (by positivity : 0 ≤ a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2).trans (hS p)
  have hh p q : 0 ≤ H p q := by
    dsimp [H]
    split_ifs
    · exact div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hsp p))
        (inv_nonneg.mpr (hsp q))) (inv_nonneg.mpr (hsp _))) (sq_nonneg _)
    · rfl
  have hr (p q : TorusSite N) (h : Nat.log 2 (cubicPairRadius p q) = k) :
      r ≤ cubicPairRadius p q ∧ cubicPairRadius p q ≤ 2 * r := by
    have hpos : cubicPairRadius p q ≠ 0 := by
      unfold cubicPairRadius cubicLegRadius
      omega
    refine ⟨?_, ?_⟩
    · simpa only [h, r] using Nat.pow_log_le_self 2 hpos
    · have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (cubicPairRadius p q)
      rw [h, pow_succ'] at he
      exact he.le
  have hp (p q : TorusSite N) (h : Nat.log 2 (cubicPairRadius p q) = k) : p ∈ B := by
    have hh := (hr p q h).2
    exact mem_filter.mpr ⟨mem_univ _, le_trans (by
      unfold cubicPairRadius cubicLegRadius
      omega) hh⟩
  have hq (p q : TorusSite N) (h : Nat.log 2 (cubicPairRadius p q) = k) : q ∈ B := by
    have hh := (hr p q h).2
    exact mem_filter.mpr ⟨mem_univ _, le_trans (by
      unfold cubicPairRadius cubicLegRadius
      omega) hh⟩
  have hsum : (∑ p, ∑ q, if Nat.log 2 (cubicPairRadius p q) = k then F p q else 0) ≤
      ∑ p ∈ B, ∑ q ∈ B, H p q := by
    simp only [B, sum_filter]
    refine sum_le_sum fun p _ => ?_
    split_ifs with hpb
    · refine sum_le_sum fun q _ => ?_
      by_cases h : Nat.log 2 (cubicPairRadius p q) = k
      · have hb := (mem_filter.mp (hq p q h)).2
        simpa [h, hb, H, hr p q h] using hF p q
      · rw [ite_eq_right h]
        split_ifs
        · exact hh p q
        · rfl
    · refine sum_nonpos fun q _ => ?_
      have hn : Nat.log 2 (cubicPairRadius p q) ≠ k := fun h =>
        hpb (mem_filter.mp (hp p q h)).2
      simp [hn]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  have h := cubic_momentum_shell ha hu S hS r (by dsimp [r]; positivity)
  have he : (r : ℝ) = (2 : ℝ) ^ k := by simp [r]
  change ((∑ p ∈ B, ∑ q ∈ B, H p q) / (N : ℝ) ^ 8) ≤
    48000000 / a ^ 3 * (((2 : ℝ) ^ k) / N) ^ 2 /
      (u + a * (((2 : ℝ) ^ k) / 2) ^ 2 / (N : ℝ) ^ 2) ^ 2
  rw [← he]
  exact h

private theorem cubic_momentum_band_by_shells {N : ℕ} [NeZero N] {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (S : TorusSite N → ℝ) (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (F : TorusSite N → TorusSite N → ℝ) (hF : ∀ p q, F p q ≤ cubicGridWeight S u p q)
    (m n : ℕ) :
    let x := a / 4 * (((2 : ℝ) ^ m) / N) ^ 2
    (∑ p, ∑ q, if Nat.log 2 (cubicPairRadius p q) ∈ Ico m (m + n) then F p q else 0) /
        (N : ℝ) ^ 8 ≤
      (192000000 / a ^ 4) * ∑ k ∈ range n, (x * 4 ^ k) / (u + x * 4 ^ k) ^ 2 := by
  classical
  intro x
  have he (p q : TorusSite N) : (if Nat.log 2 (cubicPairRadius p q) ∈ Ico m (m + n)
        then F p q else 0) =
      ∑ k ∈ range n, if Nat.log 2 (cubicPairRadius p q) = m + k then F p q else 0 := by
    let j := Nat.log 2 (cubicPairRadius p q)
    change (if j ∈ Ico m (m + n) then F p q else 0) = _
    by_cases hj : j ∈ Ico m (m + n)
    · have hab := mem_Ico.mp hj
      have ht : j - m ∈ range n := mem_range.mpr (by omega)
      rw [ite_eq_left hj, sum_eq_single_of_mem (j - m) ht]
      · simp [j, show m + (j - m) = j by omega]
      · intro k _ hne
        exact ite_eq_right (show j ≠ m + k by omega)
    · rw [ite_eq_right hj]
      symm
      refine sum_eq_zero fun k hk => ite_eq_right ?_
      have hlt : k < n := mem_range.mp hk
      intro hk'
      apply hj
      change j = m + k at hk'
      exact mem_Ico.mpr ⟨by omega, by omega⟩
  simp_rw [he]
  have hswap :
      (∑ p : TorusSite N, ∑ q : TorusSite N, ∑ k ∈ range n,
        if Nat.log 2 (cubicPairRadius p q) = m + k then F p q else 0) =
      ∑ k ∈ range n, ∑ p : TorusSite N, ∑ q : TorusSite N,
        if Nat.log 2 (cubicPairRadius p q) = m + k then F p q else 0 := by
    calc
      _ = ∑ p : TorusSite N, ∑ k ∈ range n, ∑ q : TorusSite N,
            if Nat.log 2 (cubicPairRadius p q) = m + k then F p q else 0 :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [hswap, sum_div]
  have hterm k :
      (∑ p, ∑ q, if Nat.log 2 (cubicPairRadius p q) = m + k then F p q else 0) /
          (N : ℝ) ^ 8 ≤ (192000000 / a ^ 4) * ((x * 4 ^ k) / (u + x * 4 ^ k) ^ 2) := by
    refine (cubic_bounded_grid_shell ha hu S hS F hF (m + k)).trans_eq ?_
    have hpow : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hxx : x * 4 ^ k = a * (((2 : ℝ) ^ (m + k)) / 2) ^ 2 / (N : ℝ) ^ 2 := by
      simp only [x, hpow, pow_add]
      ring
    rw [hxx]
    field_simp [ha.ne']
    ring
  simpa only [mul_sum] using sum_le_sum (s := range n) (fun k _ => hterm k)

/-- The band starts at radius `2^m` and contains the next `n` dyadic
shells. The normalized momentum sum is bounded by the reciprocal rate
plus the squared radius at the start of the band. -/
public theorem cubic_momentum_band {N : ℕ} [NeZero N] {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (S : TorusSite N → ℝ) (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (F : TorusSite N → TorusSite N → ℝ) (hF : ∀ p q, F p q ≤ cubicGridWeight S u p q)
    (m n : ℕ) :
    let x := a / 4 * (((2 : ℝ) ^ m) / N) ^ 2
    (∑ p, ∑ q, if Nat.log 2 (cubicPairRadius p q) ∈ Ico m (m + n) then F p q else 0) /
        (N : ℝ) ^ 8 ≤ 256000000 / a ^ 4 / (u + x) := by
  intro x
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hx : 0 < x := by dsimp [x]; positivity
  refine (cubic_momentum_band_by_shells ha hu S hS F hF m n).trans ?_
  refine (mul_le_mul_of_nonneg_left (cubic_dyadic_rate_sum hu hx n) (by positivity)).trans_eq ?_
  ring

/-- All pairs below a cutoff have normalized weight at most a constant
times the cutoff squared times the inverse squared rate. -/
public theorem cubic_momentum_small_ball {N : ℕ} [NeZero N] {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (S : TorusSite N → ℝ) (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (F : TorusSite N → TorusSite N → ℝ) (hF : ∀ p q, F p q ≤ cubicGridWeight S u p q)
    (hF₀ : ∀ p q, 0 ≤ F p q) (R : ℕ) :
    (∑ p, ∑ q, if cubicPairRadius p q ≤ R then F p q else 0) / (N : ℝ) ^ 8 ≤
      64000000 / a ^ 3 * ((R : ℝ) / N) ^ 2 / u ^ 2 := by
  classical
  by_cases hR : R = 0
  · have hnot (p q : TorusSite N) : ¬ cubicPairRadius p q ≤ R := by
      unfold cubicPairRadius cubicLegRadius
      omega
    simp_rw [ite_eq_right (hnot _ _)]
    simp [hR]
  let n := Nat.log 2 R
  let x := a / 4 * (1 / (N : ℝ)) ^ 2
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hx : 0 < x := by dsimp [x]; positivity
  have hd : (2 : ℝ) ^ n ≤ R := by
    exact_mod_cast Nat.pow_log_le_self 2 hR
  have hbox (p q : TorusSite N) : (if cubicPairRadius p q ≤ R then F p q else 0) ≤
      if Nat.log 2 (cubicPairRadius p q) ∈ Ico 0 (0 + (n + 1)) then F p q else 0 := by
    by_cases h : cubicPairRadius p q ≤ R
    · have hlog := Nat.log_mono_right (b := 2) h
      rw [ite_eq_left h, ite_eq_left (mem_Ico.mpr ⟨Nat.zero_le _, by dsimp [n]; omega⟩)]
    · rw [ite_eq_right h]
      split_ifs
      · exact hF₀ p q
      · rfl
  refine (div_le_div_of_nonneg_right (sum_le_sum fun p _ => sum_le_sum fun q _ => hbox p q)
    (by positivity)).trans ((cubic_momentum_band_by_shells ha hu S hS F hF 0 (n + 1)).trans ?_)
  simp only [pow_zero]
  change (192000000 / a ^ 4) * (∑ k ∈ range (n + 1), (x * 4 ^ k) / (u + x * 4 ^ k) ^ 2) ≤ _
  refine (mul_le_mul_of_nonneg_left (cubic_dyadic_small_sum hu hx n) (by positivity)).trans ?_
  have he : x * 4 ^ n = a / 4 * ((2 : ℝ) ^ n / N) ^ 2 := by
    dsimp [x]
    have hpow : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow]
    ring
  rw [he]
  calc
    _ ≤ 192000000 / a ^ 4 * (4 / 3 * (a / 4 * ((R : ℝ) / N) ^ 2) / u ^ 2) := by
      gcongr
    _ = _ := by field_simp [ha.ne']; ring

private theorem cubic_grid_max_log {N : ℕ} [NeZero N] :
    ∃ n : ℕ, ∀ p q : TorusSite N, Nat.log 2 (cubicPairRadius p q) < n := by
  classical
  let L : Finset ℕ := univ.image fun pq : TorusSite N × TorusSite N =>
    Nat.log 2 (cubicPairRadius pq.1 pq.2)
  obtain ⟨n, hn⟩ := L.exists_nat_subset_range
  exact ⟨n, fun p q => mem_range.mp (hn (mem_image.mpr ⟨(p, q), mem_univ _, rfl⟩))⟩

/-- The normalized grid sum multiplied by the rate is uniformly bounded,
including the zero momentum terms. -/
public theorem cubic_momentum_uniform {N : ℕ} [NeZero N] {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (S : TorusSite N → ℝ) (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (F : TorusSite N → TorusSite N → ℝ) (hF : ∀ p q, F p q ≤ cubicGridWeight S u p q) :
    u * ((∑ p, ∑ q, F p q) / (N : ℝ) ^ 8) ≤ 256000000 / a ^ 4 := by
  obtain ⟨n, hn⟩ := cubic_grid_max_log (N := N)
  have he (p q : TorusSite N) : Nat.log 2 (cubicPairRadius p q) ∈ Ico 0 (0 + n) :=
    mem_Ico.mpr ⟨Nat.zero_le _, by simpa using hn p q⟩
  have hb := cubic_momentum_band ha hu S hS F hF 0 n
  simp only [he, ite_true, pow_zero] at hb
  refine (mul_le_mul_of_nonneg_left hb hu.le).trans ?_
  have hd : 0 < u + a / 4 * (1 / (N : ℝ)) ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hd]
  nlinarith only [show 0 ≤ (256000000 / a ^ 4) * (a / 4 * (1 / (N : ℝ)) ^ 2) by positivity]

/-- The part above a positive radius has mass bounded by a constant
times the inverse squared radius, independently of the rate. -/
public theorem cubic_momentum_large_tail {N : ℕ} [NeZero N] {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (S : TorusSite N → ℝ) (hS : ∀ p, a * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ S p)
    (F : TorusSite N → TorusSite N → ℝ) (hF : ∀ p q, F p q ≤ cubicGridWeight S u p q)
    (hF₀ : ∀ p q, 0 ≤ F p q) (R : ℕ) (hR : 0 < R) :
    (∑ p, ∑ q, if R ≤ cubicPairRadius p q then F p q else 0) / (N : ℝ) ^ 8 ≤
      4096000000 / a ^ 5 / ((R : ℝ) / N) ^ 2 := by
  classical
  obtain ⟨n, hn⟩ := cubic_grid_max_log (N := N)
  let m := Nat.log 2 R
  let x := a / 4 * (((2 : ℝ) ^ m) / N) ^ 2
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hbox (p q : TorusSite N) : (if R ≤ cubicPairRadius p q then F p q else 0) ≤
      if Nat.log 2 (cubicPairRadius p q) ∈ Ico m (m + n) then F p q else 0 := by
    by_cases h : R ≤ cubicPairRadius p q
    · exact le_of_eq (by rw [ite_eq_left h,
        ite_eq_left (mem_Ico.mpr ⟨Nat.log_mono_right h, (hn p q).trans_le (Nat.le_add_left _ _)⟩)])
    · rw [ite_eq_right h]
      split_ifs
      · exact hF₀ p q
      · rfl
  refine (div_le_div_of_nonneg_right (sum_le_sum fun p _ => sum_le_sum fun q _ => hbox p q)
    (by positivity)).trans ((cubic_momentum_band ha hu S hS F hF m n).trans ?_)
  change 256000000 / a ^ 4 / (u + x) ≤ _
  have hk : (R : ℝ) / 2 ≤ (2 : ℝ) ^ m := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
    rw [← show m = Nat.log 2 R from rfl, pow_succ] at hh
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast hh.le
  let y := a / 16 * ((R : ℝ) / N) ^ 2
  have hy : 0 < y := by dsimp [y]; positivity
  have hyx : y ≤ u + x := by
    have hc : y = a / 4 * (((R : ℝ) / 2) / N) ^ 2 := by dsimp [y]; ring
    rw [hc]
    apply le_add_of_nonneg_of_le hu.le
    dsimp [x]
    gcongr
  refine (div_le_div_of_nonneg_left (by positivity) hy hyx).trans_eq ?_
  dsimp [y]
  field_simp [ha.ne', hN.ne', hR'.ne']
  ring

end Phi44.Proofs
