module

public import SigmaModel.Statements.FieldLimit.PathRates

/-! Scalar estimates in the profile-path rate, L8268–L8278. -/

public section

open scoped ENNReal

namespace SigmaModel.FieldPathCoupling

theorem side_lower {L : ℕ} (hL : 2 ≤ L) {r B : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B) :
    1 ≤ fieldMin r B ∧ fieldMin r B ≤ fieldSide L r B := by
  have hmin : 1 ≤ fieldMin r B := le_min hr (Real.one_le_rpow hB (by norm_num))
  refine ⟨hmin, ?_⟩
  have hmin0 : 0 < fieldMin r B := by linarith
  have hmr : fieldMin r B ≤ r := min_le_left _ _
  have hLr : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog := Real.log_pos hLr
  unfold fieldSide fieldLevel
  apply (le_div_iff₀ (by positivity)).2
  have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hmin0).2 hmr)) hlog.le)
  have hfl' := (le_div_iff₀ hlog).1 hfl
  have hp : (L : ℝ) ^ ⌊Real.log (r / fieldMin r B) / Real.log L⌋₊ ≤
      r / fieldMin r B := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).1
    rw [Real.log_pow]
    exact hfl'
  linarith [(le_div_iff₀ hmin0).1 hp]

theorem grid_count {m : ℝ} (hm : 1 ≤ m) {k : ℕ} :
    let N := ⌈m ^ (1 / 50 : ℝ)⌉₊
    0 < N ∧ m ^ (1 / 50 : ℝ) ≤ (N : ℝ) ∧
      ((k * (N + 1) : ℕ) : ℝ) ≤ 3 * k * m ^ (1 / 50 : ℝ) := by
  intro N
  have hp : 1 ≤ m ^ (1 / 50 : ℝ) := Real.one_le_rpow hm (by norm_num)
  have hx : m ^ (1 / 50 : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hn : (N : ℝ) < m ^ (1 / 50 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨by exact_mod_cast (show (0 : ℝ) < N by linarith), hx, ?_⟩
  push_cast
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by positivity)
    (show 0 ≤ 3 * m ^ (1 / 50 : ℝ) - ((N : ℝ) + 1) by linarith)]

private theorem log_bound {m : ℝ} (hm : 1 ≤ m) :
    Real.log (2 * m) ≤ 2048 * m ^ (1 / 1024 : ℝ) := by
  have h := Real.log_le_rpow_div (x := 2 * m) (ε := 1 / 1024) (by positivity) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h
  have h2 : (2 : ℝ) ^ (1 / 1024 : ℝ) ≤ 2 := by
    calc
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  linarith [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity : 0 ≤ m) (1 / 1024 : ℝ))]

theorem grid_cost_bound {m K : ℝ} (hm : 1 ≤ m) (hK : 0 ≤ K)
    {k J : ℕ} (hk : 1 ≤ k) (hJ : (J : ℝ) ≤ 3 * k * m ^ (1 / 50 : ℝ)) :
    fieldCouplingCost m (m ^ (1 / 32 : ℝ)) K J ≤
      6200 * K * (k : ℝ) ^ (5 / 4 : ℝ) * m ^ (-(1 / 256 : ℝ)) := by
  have hm0 : 0 < m := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let Q := (k : ℝ) ^ (5 / 4 : ℝ)
  have hsJ : √(J : ℝ) ≤ 3 * Q * m ^ (1 / 100 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_le_rpow (by positivity) hJ (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm0.le]
    norm_num
    have h3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
      calc
        _ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num))
        (by positivity) (by norm_num)) (by positivity)
  have hpJ : (J : ℝ) ^ (5 / 4 : ℝ) ≤ 9 * Q * m ^ (1 / 40 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hJ (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm0.le]
    norm_num
    have h3 : (3 : ℝ) ^ (5 / 4 : ℝ) ≤ 9 := by
      calc
        _ ≤ 3 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by norm_num
    gcongr
  have hlog0 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  have hlog := log_bound hm
  unfold fieldCouplingCost
  simp_rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hm0.le, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le,
    ← Real.rpow_mul hm0.le]
  norm_num
  have h1 : 3 * Q * m ^ (1 / 100 : ℝ) *
      (2048 * m ^ (1 / 1024 : ℝ) / m ^ (1 / 64 : ℝ)) ≤
      6144 * Q * m ^ (-(1 / 256 : ℝ)) := by
    calc
      _ = 6144 * Q * m ^ (1 / 100 + 1 / 1024 - 1 / 64 : ℝ) := by
        rw [Real.rpow_sub hm0, Real.rpow_add hm0]
        ring
      _ ≤ _ := by
        gcongr
        norm_num
  have h2 : 3 * Q * m ^ (1 / 100 : ℝ) * (m ^ (5 / 32 : ℝ) / m) ≤
      3 * Q * m ^ (-(1 / 256 : ℝ)) := by
    calc
      _ = 3 * Q * m ^ (1 / 100 + 5 / 32 - 1 : ℝ) := by
        rw [Real.rpow_sub hm0, Real.rpow_add hm0, Real.rpow_one]
        ring
      _ ≤ _ := by
        gcongr
        norm_num
  have h3 : 9 * Q * m ^ (1 / 40 : ℝ) * m ^ (9 / 64 : ℝ) / m ^ (1 / 2 : ℝ) ≤
      9 * Q * m ^ (-(1 / 256 : ℝ)) := by
    calc
      _ = 9 * Q * m ^ (1 / 40 + 9 / 64 - 1 / 2 : ℝ) := by
        rw [Real.rpow_sub hm0, Real.rpow_add hm0]
        ring
      _ ≤ _ := by
        gcongr
        norm_num
  have hsum : √(J : ℝ) * (Real.log (2 * m) / m ^ (1 / 64 : ℝ) +
        m ^ (5 / 32 : ℝ) / m) +
        (J : ℝ) ^ (5 / 4 : ℝ) * m ^ (9 / 64 : ℝ) / m ^ (1 / 2 : ℝ) ≤
      6156 * Q * m ^ (-(1 / 256 : ℝ)) := by
    rw [mul_add]
    have h₁ : √(J : ℝ) * (Real.log (2 * m) / m ^ (1 / 64 : ℝ)) ≤ _ :=
      (mul_le_mul hsJ (div_le_div_of_nonneg_right hlog (by positivity))
        (by positivity) (by positivity)).trans h1
    have h₂ : √(J : ℝ) * (m ^ (5 / 32 : ℝ) / m) ≤ _ :=
      (mul_le_mul_of_nonneg_right hsJ (by positivity)).trans h2
    have h₃ := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpJ (Real.rpow_nonneg hm0.le (9 / 64 : ℝ)))
        (Real.rpow_nonneg hm0.le (1 / 2 : ℝ))).trans h3
    linarith
  rw [Real.sqrt_eq_rpow] at hsum
  norm_num at hsum
  calc
    _ ≤ K * (6156 * Q * m ^ (-(1 / 256 : ℝ))) := by gcongr
    _ ≤ _ := by dsimp [Q]; nlinarith [mul_nonneg (mul_nonneg hK (Real.rpow_nonneg
      (show (0 : ℝ) ≤ k by positivity) (5 / 4 : ℝ))) (Real.rpow_nonneg hm0.le (-(1 / 256 : ℝ)))]

theorem grid_modulus_rate {m : ℝ} (hm : 1 ≤ m) {N : ℕ}
    (hN : m ^ (1 / 50 : ℝ) ≤ (N : ℝ)) :
    (N : ℝ) ^ (-(7 / 16 : ℝ)) ≤ (m ^ (-(1 / 256 : ℝ))) ^ 2 := by
  have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) _) hN
    (show (-(7 / 16 : ℝ)) ≤ 0 by norm_num)
  rw [← Real.rpow_mul (by positivity : 0 ≤ m)] at h
  refine h.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ m)]
  apply Real.rpow_le_rpow_of_exponent_le hm
  norm_num

end SigmaModel.FieldPathCoupling
