module

public import Phi44Eps.Statements.Foundations.FndA.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The resolvent on a line in closed form

`lineResolvent` proves `LineResolvent.Stmt`. Both sides of each formula solve the same difference equation `m u(n) - c (u(n+1) + u(n-1)) = δ₀(n)`, on `ℤ` or on `ℤ/N`. They are bounded, and since
`2|c| < m` the equation has at most one bounded solution (`eq_zero_of_contraction`).
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.ResolventReflection

/-- A bounded function whose bounds improve by a factor `r < 1` is zero. -/
theorem eq_zero_of_contraction {X : Type*} {d : X → ℝ} {r M : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hM : ∀ x, |d x| ≤ M)
    (h : ∀ B, (∀ x, |d x| ≤ B) → ∀ x, |d x| ≤ r * B) (x : X) : d x = 0 := by
  have hk (k : ℕ) : ∀ x, |d x| ≤ r ^ k * M := by
    induction k with
    | zero => simpa using hM
    | succ k ih => intro x; rw [pow_succ', mul_assoc]; exact h _ ih x
  have ht : Filter.Tendsto (fun k : ℕ => r ^ k * M) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const M
  exact abs_nonpos_iff.mp (ge_of_tendsto' ht fun k => hk k x)

private theorem step_bound {m c a b d B : ℝ} (hm : 2 * |c| < m) (h : m * d = c * (a + b)) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |d| ≤ 2 * |c| / m * B := by
  have hm0 : 0 < m := lt_of_le_of_lt (by positivity) hm
  have h1 : m * |d| = |c| * |a + b| := by rw [← abs_mul, ← h, abs_mul, abs_of_pos hm0]
  have h2 : |c| * |a + b| ≤ |c| * (2 * B) :=
    mul_le_mul_of_nonneg_left ((abs_add_le a b).trans (by linarith)) (abs_nonneg c)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
  linarith

private theorem den_pos {m c : ℝ} (hm : 2 * |c| < m) (θ : ℝ) : 0 < m - 2 * c * Real.cos θ := by
  have h1 : c * Real.cos θ ≤ |c| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one θ)
  linarith

/-- The algebra of `q = √(m² - 4c²)` and `l = 2c/(m+q)`. -/
private theorem root_facts {m c : ℝ} (hm : 2 * |c| < m) :
    let q : ℝ := √(m ^ 2 - 4 * c ^ 2)
    let l : ℝ := 2 * c / (m + q)
    0 < q ∧ |l| < 1 ∧ m - 2 * c * l = q ∧ m * l = c * (1 + l ^ 2) := by
  intro q l
  have hm0 : 0 < m := lt_of_le_of_lt (by positivity) hm
  have hpos : 0 < m ^ 2 - 4 * c ^ 2 := by
    have := sq_abs c
    have := abs_nonneg c
    nlinarith
  have hq : 0 < q := Real.sqrt_pos.mpr hpos
  have hq2 : q ^ 2 = m ^ 2 - 4 * c ^ 2 := Real.sq_sqrt hpos.le
  have hs : 0 < m + q := by positivity
  have hl : l * (m + q) = 2 * c := div_mul_cancel₀ _ hs.ne'
  have h1 : m - 2 * c * l = q := by
    have : (m - 2 * c * l - q) * (m + q) = 0 := by linear_combination (-2 * c) * hl - hq2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hs.ne'
  refine ⟨hq, ?_, h1, ?_⟩
  · rw [abs_div, abs_of_pos hs, div_lt_one hs, abs_mul, abs_two]
    linarith
  · linear_combination l / 2 * h1 + hl / 2

private theorem cos_shift (a θ : ℝ) : Real.cos (a + θ) + Real.cos (a - θ) = 2 * Real.cos θ * Real.cos a := by
  rw [Real.cos_add, Real.cos_sub]; ring

private theorem quotient_eq {m c : ℝ} (hm : 2 * |c| < m) (a θ : ℝ) :
    m * (Real.cos a / (m - 2 * c * Real.cos θ)) - c * (Real.cos (a + θ) / (m - 2 * c * Real.cos θ) + Real.cos (a - θ) / (m - 2 * c * Real.cos θ)) =
      Real.cos a := by
  have h := (den_pos hm θ).ne'
  rw [← add_div, cos_shift]
  field_simp

private theorem quotient_le {m c : ℝ} (hm : 2 * |c| < m) (a θ : ℝ) :
    |Real.cos a / (m - 2 * c * Real.cos θ)| ≤ (m - 2 * |c|)⁻¹ := by
  have h1 : c * Real.cos θ ≤ |c| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one θ)
  rw [abs_div, abs_of_pos (den_pos hm θ), div_eq_mul_inv]
  have h2 : (m - 2 * c * Real.cos θ)⁻¹ ≤ (m - 2 * |c|)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (den_pos hm θ).le) (Real.abs_cos_le_one a)).trans h2

/-! ### The line `ℤ` -/

private noncomputable def lineInt (m c : ℝ) (n : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Real.cos (n * θ) / (m - 2 * c * Real.cos θ)

private theorem lineInt_integrable {m c : ℝ} (hm : 2 * |c| < m) (n : ℤ) :
    IntervalIntegrable (fun θ => Real.cos (n * θ) / (m - 2 * c * Real.cos θ)) volume (-Real.pi) Real.pi :=
  (Continuous.div (by fun_prop) (by fun_prop) fun θ => (den_pos hm θ).ne').intervalIntegrable _ _

private theorem integral_cos_int (n : ℤ) : ∫ θ in (-Real.pi)..Real.pi, Real.cos (n * θ) = if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left _ hn, integral_sin_sub_sin_aux n]
    simp
where
  integral_sin_sub_sin_aux (n : ℤ) : ∫ x in (n : ℝ) * -Real.pi..(n : ℝ) * Real.pi, Real.cos x = 0 := by
    rw [integral_cos, mul_neg, Real.sin_neg, Real.sin_int_mul_pi]; simp

private theorem lineInt_eq {m c : ℝ} (hm : 2 * |c| < m) (n : ℤ) :
    m * lineInt m c n - c * (lineInt m c (n + 1) + lineInt m c (n - 1)) = if n = 0 then 1 else 0 := by
  have key : m * (∫ θ in (-Real.pi)..Real.pi, Real.cos (n * θ) / (m - 2 * c * Real.cos θ)) -
      c * ((∫ θ in (-Real.pi)..Real.pi, Real.cos ((n + 1 : ℤ) * θ) / (m - 2 * c * Real.cos θ)) +
        ∫ θ in (-Real.pi)..Real.pi, Real.cos ((n - 1 : ℤ) * θ) / (m - 2 * c * Real.cos θ)) = if n = 0 then 2 * Real.pi else 0 := by
    rw [← integral_cos_int n, ← intervalIntegral.integral_add (lineInt_integrable hm _) (lineInt_integrable hm _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((lineInt_integrable hm _).const_mul _)
        (((lineInt_integrable hm _).add (lineInt_integrable hm _)).const_mul _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h := quotient_eq hm (n * θ) θ
    have e1 : ((n + 1 : ℤ) : ℝ) * θ = n * θ + θ := by push_cast; ring
    have e2 : ((n - 1 : ℤ) : ℝ) * θ = n * θ - θ := by push_cast; ring
    simp only [e1, e2]
    exact h
  have hpi := Real.pi_ne_zero
  unfold lineInt
  calc _ = (2 * Real.pi)⁻¹ * (if n = 0 then 2 * Real.pi else 0) := by rw [← key]; ring
    _ = _ := by split_ifs <;> simp; field_simp

private theorem lineInt_le {m c : ℝ} (hm : 2 * |c| < m) (n : ℤ) : |lineInt m c n| ≤ (m - 2 * |c|)⁻¹ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun θ => Real.cos (n * θ) / (m - 2 * c * Real.cos θ)) (C := (m - 2 * |c|)⁻¹) fun θ _ => quotient_le hm _ θ
  have hpi := Real.pi_pos
  rw [Real.norm_eq_abs, show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  unfold lineInt
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), inv_mul_le_iff₀ (by positivity)]
  linarith

private theorem closed_eq {m c l q : ℝ} (hq : 0 < q) (h1 : m - 2 * c * l = q) (h2 : m * l = c * (1 + l ^ 2)) (n : ℤ) :
    m * (l ^ n.natAbs / q) - c * (l ^ (n + 1).natAbs / q + l ^ (n - 1).natAbs / q) = if n = 0 then 1 else 0 := by
  have hq' := hq.ne'
  rcases lt_trichotomy n 0 with hn | hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    rw [show (-((k : ℤ) + 1)).natAbs = k + 1 by omega, show (-((k : ℤ) + 1) + 1).natAbs = k by omega,
      show (-((k : ℤ) + 1) - 1).natAbs = k + 2 by omega, ite_eq_right (by omega)]
    field_simp
    linear_combination l ^ k * h2
  · subst hn
    simp only [Int.natAbs_zero, zero_add, zero_sub, Int.natAbs_neg, Int.natAbs_one, pow_zero, pow_one, ite_true]
    field_simp
    linear_combination h1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [show ((k : ℤ) + 1).natAbs = k + 1 by omega, show ((k : ℤ) + 1 + 1).natAbs = k + 2 by omega,
      show ((k : ℤ) + 1 - 1).natAbs = k by omega, ite_eq_right (by omega)]
    field_simp
    linear_combination l ^ k * h2

/-! ### The circle `ℤ/N` -/

private noncomputable def circleSum (m c : ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ range N, Real.cos (2 * Real.pi * k * n / N) / (m - 2 * c * Real.cos (2 * Real.pi * k / N))

private theorem sum_cos_eq_zero {N n : ℕ} (hn : 0 < n) (hnN : n < N) : ∑ k ∈ range N, Real.cos (2 * Real.pi * k * n / N) = 0 := by
  have hN : N ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζdef
  have h1 : ζ ^ n ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hn.ne' hnN
  have h2 : ∑ k ∈ range N, (ζ ^ n) ^ k = 0 := by
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n N, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
  have h3 := congrArg Complex.re h2
  rw [Complex.re_sum, Complex.zero_re] at h3
  rw [← h3]
  refine sum_congr rfl fun k _ => ?_
  rw [hζdef, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

private theorem circleSum_eq {m c : ℝ} (hm : 2 * |c| < m) (N : ℕ) (n : ℤ) :
    m * circleSum m c N n - c * (circleSum m c N (n + 1) + circleSum m c N (n - 1)) =
      (N : ℝ)⁻¹ * ∑ k ∈ range N, Real.cos (2 * Real.pi * k * n / N) := by
  have h (k : ℕ) := quotient_eq hm (2 * Real.pi * k * n / N) (2 * Real.pi * k / N)
  have key : ∑ k ∈ range N, Real.cos (2 * Real.pi * k * n / N) =
      m * (∑ k ∈ range N, Real.cos (2 * Real.pi * k * n / N) / (m - 2 * c * Real.cos (2 * Real.pi * k / N))) -
      c * ((∑ k ∈ range N, Real.cos (2 * Real.pi * k * (n + 1 : ℤ) / N) / (m - 2 * c * Real.cos (2 * Real.pi * k / N))) +
        ∑ k ∈ range N, Real.cos (2 * Real.pi * k * (n - 1 : ℤ) / N) / (m - 2 * c * Real.cos (2 * Real.pi * k / N))) := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have e1 : 2 * Real.pi * k * ((n + 1 : ℤ) : ℝ) / N = 2 * Real.pi * k * n / N + 2 * Real.pi * k / N := by push_cast; ring
    have e2 : 2 * Real.pi * k * ((n - 1 : ℤ) : ℝ) / N = 2 * Real.pi * k * n / N - 2 * Real.pi * k / N := by push_cast; ring
    rw [e1, e2, h k]
  unfold circleSum
  rw [key]
  ring

private theorem circleSum_period {m c : ℝ} {N : ℕ} (hN : 0 < N) (n : ℤ) : circleSum m c N (n + N) = circleSum m c N n := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold circleSum
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [show 2 * Real.pi * k * ((n + N : ℤ) : ℝ) / N = 2 * Real.pi * k * n / N + k * (2 * Real.pi) by push_cast; field_simp,
    Real.cos_add_nat_mul_two_pi]

/-- The solution of the difference equation on `{0, …, N}` with periodic boundary conditions. -/
private theorem circle_unique {m c : ℝ} (hm : 2 * |c| < m) {M : ℕ} {d : ℕ → ℝ} (hper : d (M + 1) = d 0)
    (h0 : m * d 0 = c * (d 1 + d M)) (hin : ∀ n < M, m * d (n + 1) = c * (d (n + 2) + d n)) (n : ℕ) (hn : n ≤ M + 1) : d n = 0 := by
  have hm0 : 0 < m := lt_of_le_of_lt (by positivity) hm
  refine eq_zero_of_contraction (X := Fin (M + 2)) (d := fun i => d i) (r := 2 * |c| / m) (M := ∑ i ∈ range (M + 2), |d i|) (by positivity)
    ((div_lt_one hm0).mpr hm) (fun i => single_le_sum (f := fun i => |d i|) (fun _ _ => abs_nonneg _) (mem_range.mpr i.2)) ?_ ⟨n, by omega⟩
  intro B hB
  have hB' (j : ℕ) (hj : j ≤ M + 1) : |d j| ≤ B := hB ⟨j, by omega⟩
  have hz : |d 0| ≤ 2 * |c| / m * B := step_bound hm h0 (hB' 1 (by omega)) (hB' M (by omega))
  rintro ⟨i, hi⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact hz
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rcases Nat.lt_or_ge j M with hj | hj
    · exact step_bound hm (hin j hj) (hB' _ (by omega)) (hB' _ (by omega))
    · obtain rfl : j = M := by omega
      simpa only [hper] using hz

private theorem circle_formula {m c l q : ℝ} (hm : 2 * |c| < m) (hq : 0 < q) (hl : |l| < 1) (h1 : m - 2 * c * l = q) (h2 : m * l = c * (1 + l ^ 2))
    {N : ℕ} (hN : 0 < N) (n : ℕ) (hn : n ≤ N) : circleSum m c N n = (l ^ n + l ^ (N - n)) / ((1 - l ^ N) * q) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hlN : 1 - l ^ (M + 1) ≠ 0 := by
    have : |l ^ (M + 1)| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg l) hl (by omega)
    have := (abs_lt.mp this).2
    linarith
  have hD : (1 - l ^ (M + 1)) * q ≠ 0 := mul_ne_zero hlN hq.ne'
  rw [← sub_eq_zero]
  refine circle_unique hm (M := M) (d := fun n : ℕ => circleSum m c (M + 1) n - (l ^ n + l ^ (M + 1 - n)) / ((1 - l ^ (M + 1)) * q)) ?_ ?_ ?_ n hn
  · have := circleSum_period (m := m) (c := c) hN 0
    rw [zero_add] at this
    simp only [Nat.cast_zero, this, Nat.sub_self, Nat.sub_zero, add_comm]
  · have e := circleSum_eq hm (M + 1) 0
    have hp := circleSum_period (m := m) (c := c) hN (-1)
    rw [show (-1 : ℤ) + ((M + 1 : ℕ) : ℤ) = (M : ℤ) by push_cast; ring] at hp
    have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [zero_add, zero_sub, ← hp] at e
    simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hne] at e
    have e' : m * ((l ^ 0 + l ^ (M + 1 - 0)) / ((1 - l ^ (M + 1)) * q)) -
        c * ((l ^ 1 + l ^ (M + 1 - 1)) / ((1 - l ^ (M + 1)) * q) + (l ^ M + l ^ (M + 1 - M)) / ((1 - l ^ (M + 1)) * q)) = 1 := by
      rw [Nat.sub_zero, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      field_simp
      linear_combination (1 - l ^ (M + 1)) * h1 + 2 * l ^ M * h2
    simp only [Nat.cast_zero, Nat.cast_one]
    linear_combination e - e'
  · intro j hj
    have e := circleSum_eq hm (M + 1) ((j + 1 : ℕ) : ℤ)
    have hs := sum_cos_eq_zero (N := M + 1) (n := j + 1) (by omega) (by omega)
    rw [show (((j + 1 : ℕ) : ℤ) : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, hs, mul_zero,
      show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by push_cast; ring, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring] at e
    obtain ⟨r, rfl⟩ : ∃ r, M = j + r + 1 := ⟨M - j - 1, by omega⟩
    have e' : m * ((l ^ (j + 1) + l ^ (j + r + 1 + 1 - (j + 1))) / ((1 - l ^ (j + r + 1 + 1)) * q)) -
        c * ((l ^ (j + 2) + l ^ (j + r + 1 + 1 - (j + 2))) / ((1 - l ^ (j + r + 1 + 1)) * q) +
          (l ^ j + l ^ (j + r + 1 + 1 - j)) / ((1 - l ^ (j + r + 1 + 1)) * q)) = 0 := by
      rw [show j + r + 1 + 1 - (j + 1) = r + 1 by omega, show j + r + 1 + 1 - (j + 2) = r by omega, show j + r + 1 + 1 - j = r + 2 by omega]
      field_simp
      linear_combination (l ^ j + l ^ r) * h2
    linear_combination e - e'

end Phi44Eps.Proofs.ResolventReflection

namespace Phi44Eps.Proofs

open ResolventReflection in
/-- **The resolvent on a line**, on `ℤ` and on `ℤ/N`. -/
theorem lineResolvent : Phi44Eps.LineResolvent.Stmt := by
  intro m c hm q l
  obtain ⟨hq, hl, h1, h2⟩ := root_facts hm
  refine ⟨hq, hl, fun n => ?_, fun N n hN hn => circle_formula hm hq hl h1 h2 hN n hn⟩
  have hm0 : 0 < m := lt_of_le_of_lt (by positivity) hm
  rw [← sub_eq_zero]
  refine eq_zero_of_contraction (d := fun n : ℤ => lineInt m c n - l ^ n.natAbs / q) (r := 2 * |c| / m) (M := (m - 2 * |c|)⁻¹ + q⁻¹) (by positivity)
    ((div_lt_one hm0).mpr hm) (fun n => ?_) (fun B hB n => ?_) n
  · refine (abs_sub _ _).trans (add_le_add (lineInt_le hm n) ?_)
    rw [abs_div, abs_of_pos hq, abs_pow, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hq.le) (pow_le_one₀ (abs_nonneg l) hl.le)
  · refine step_bound hm ?_ (hB (n + 1)) (hB (n - 1))
    linear_combination lineInt_eq hm n - closed_eq hq h1 h2 n

end Phi44Eps.Proofs
