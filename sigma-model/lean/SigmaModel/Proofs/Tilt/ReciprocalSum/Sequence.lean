module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Reciprocal sum of a sequence with logarithmic increments

The real-sequence part of `TiltReciprocalSum`, P2:L5524–5528. If `b (i+1) - b i` is
`-γ - γ/(2π b i)` up to geometric, `b i ^ (-3/2)` and period errors, and `b i` is comparable with
`H + J - i`, then `γ ∑_{lo ≤ i < hi} 1/b i = log (b lo / b hi) + O(1/b hi)`.
-/

public section

open Real Finset

namespace SigmaModel.TiltReciprocalSum

/-- One step: `γ / x` is `log (x / y)` up to the increment error and quadratic errors. -/
theorem abs_div_sub_log_le {γ x y E : ℝ} (hγ : 0 ≤ γ) (hx : 0 < x) (hy : x / 2 ≤ y)
    (h : |y - x + γ + γ / (2 * π * x)| ≤ E) :
    |γ / x - log (x / y)| ≤ γ / (2 * π) / x ^ 2 + E / x + 2 * ((y - x) / x) ^ 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  set u := (y - x) / x with hu
  have h1u : 1 + u = y / x := by rw [hu]; field_simp; ring
  have h1u2 : 1 / 2 ≤ 1 + u := by
    rw [h1u, le_div_iff₀ hx]; linarith
  have h1u0 : 0 < 1 + u := by linarith
  have hlog : log (x / y) = -log (1 + u) := by
    rw [h1u, ← log_inv, inv_div]
  have hup : log (1 + u) - u ≤ 0 := by
    have := log_le_sub_one_of_pos h1u0
    linarith
  have hlow : -(2 * u ^ 2) ≤ log (1 + u) - u := by
    have h1 := one_sub_inv_le_log_of_pos h1u0
    have h2 : (1 + u)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1u0 two_pos]; linarith
    have h3 : 1 - (1 + u)⁻¹ = u - u ^ 2 * (1 + u)⁻¹ := by
      have := h1u0.ne'
      field_simp
      ring
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
    linarith
  have hmain : γ / x - log (x / y) =
      (y - x + γ + γ / (2 * π * x)) / x - γ / (2 * π) / x ^ 2 + (log (1 + u) - u) := by
    rw [hlog, hu]
    field_simp
    ring
  have hd : |(y - x + γ + γ / (2 * π * x)) / x| ≤ E / x := by
    rw [abs_div, abs_of_pos hx]
    gcongr
  have hg : 0 ≤ γ / (2 * π) / x ^ 2 := by positivity
  have hd' := abs_le.mp hd
  rw [hmain, abs_le]
  constructor <;> linarith [hd'.1, hd'.2, sq_nonneg u]

/-- The squared reciprocals of `T + 1, T + 2, …` add up to at most `1 / T`. -/
theorem sum_inv_sq_shift_le {T : ℝ} (hT : 0 < T) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ i ∈ Ico lo hi, ((T + ((hi : ℝ) - i)) ^ 2)⁻¹ ≤ T⁻¹ := by
  let f : ℕ → ℝ := fun i => (T + ((hi : ℝ) - i))⁻¹
  have hstep : ∀ i ∈ Ico lo hi, ((T + ((hi : ℝ) - i)) ^ 2)⁻¹ ≤ f (i + 1) - f i := by
    intro i hi'
    have hi1 : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (mem_Ico.mp hi').2
    simp only [f, Nat.cast_add, Nat.cast_one]
    set a := T + ((hi : ℝ) - i) with ha
    have ha1 : T + ((hi : ℝ) - (i + 1)) = a - 1 := by rw [ha]; ring
    have ha0 : 0 < a - 1 := by rw [ha]; linarith
    have ha2 : 0 < a := by linarith
    have hdiff : (a - 1)⁻¹ - a⁻¹ = (a * (a - 1))⁻¹ := by
      have := ha0.ne'
      have := ha2.ne'
      field_simp
      ring
    rw [ha1, hdiff]
    exact inv_anti₀ (mul_pos ha2 ha0) (by nlinarith)
  refine (sum_le_sum hstep).trans ?_
  rw [sum_Ico_sub f h]
  have h1 : f hi = T⁻¹ := by simp [f]
  have h2 : 0 ≤ f lo := by
    have : (lo : ℝ) ≤ hi := by exact_mod_cast h
    exact inv_nonneg.mpr (by linarith)
  linarith

/-- The powers `q ^ (J - i)` over `i < hi ≤ J` add up to at most `1 / (1 - q)`. -/
theorem sum_pow_sub_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {lo hi J : ℕ} (h : lo ≤ hi)
    (hJ : hi ≤ J) : ∑ i ∈ Ico lo hi, q ^ (J - i) ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := by linarith
  have hstep : ∀ i ∈ Ico lo hi,
      q ^ (J - i) * (1 - q) ≤ q ^ (J - (i + 1)) - q ^ (J - i) := by
    intro i hi'
    have hiJ : i < J := lt_of_lt_of_le (mem_Ico.mp hi').2 hJ
    have he : J - i = J - (i + 1) + 1 := by omega
    have hle : q ^ (J - i) ≤ q ^ (J - (i + 1)) :=
      pow_le_pow_of_le_one hq hq1.le (by omega)
    rw [he, pow_succ] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_right hle h1q.le]
  have hsum := sum_le_sum hstep
  rw [← sum_mul, sum_Ico_sub (fun i => q ^ (J - i)) h] at hsum
  have h1 : q ^ (J - hi) ≤ 1 := pow_le_one₀ hq hq1.le
  have h2 : 0 ≤ q ^ (J - lo) := pow_nonneg hq _
  rw [inv_eq_one_div, le_div_iff₀ h1q]
  linarith

/-- The reciprocal sum, P2:L5524–5528, for a real sequence. The constant depends only on the rate
`γ`, the comparison constant `C` and the two geometric ratios. -/
theorem exists_abs_sum_inv_sub_log_le {γ C ρ q : ℝ} (hγ : 0 ≤ γ) (hC : 0 < C)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hq : 0 ≤ q) (hq1 : q < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : ℕ → ℝ) (H : ℝ) (J lo hi : ℕ), 1 ≤ H → lo ≤ hi → hi ≤ J →
      (∀ i ≤ J, H ≤ b i ∧ (H + (J - i : ℕ)) / C ≤ b i ∧ b i ≤ C * (H + (J - i : ℕ))) →
      (∀ i < J, b i / 2 ≤ b (i + 1) ∧
        |b (i + 1) - b i + γ + γ / (2 * π * b i)| ≤
          C * (ρ ^ i + (b i) ^ (-(3 / 2 : ℝ)) + q ^ (J - i))) →
      |γ * (∑ i ∈ Ico lo hi, (b i)⁻¹) - log (b lo / b hi)| ≤ K / b hi := by
  set M := γ + γ / (2 * π) + 3 * C with hM
  set A := γ / (2 * π) + 2 * M ^ 2 + C with hA
  have hρ' : 0 < 1 - ρ := by linarith
  have hq' : 0 < 1 - q := by linarith
  have hγπ : 0 ≤ γ / (2 * π) := by positivity
  have hA0 : 0 < A := by
    have := sq_nonneg M
    linarith
  refine ⟨C ^ 3 * (A + (1 - ρ)⁻¹ + (1 - q)⁻¹), ?_, ?_⟩
  · have := inv_pos.mpr hρ'
    have := inv_pos.mpr hq'
    positivity
  intro b H J lo hi hH hlh hhJ hb hstep
  set T : ℝ := H + (J - hi : ℕ) with hT
  have hT1 : 1 ≤ T := by
    have : (0 : ℝ) ≤ (J - hi : ℕ) := Nat.cast_nonneg _
    linarith
  have hT0 : 0 < T := by linarith
  have hpos : ∀ i ≤ J, 0 < b i := fun i hi' => by linarith [(hb i hi').1]
  have hbhi : 0 < b hi := hpos hi hhJ
  have hTinv : T⁻¹ ≤ C / b hi := by
    rw [inv_eq_one_div, div_le_div_iff₀ hT0 hbhi, one_mul]
    exact (hb hi hhJ).2.2
  -- the logarithm telescopes
  have htel : log (b lo / b hi) = ∑ i ∈ Ico lo hi, log (b i / b (i + 1)) := by
    have h1 : ∑ i ∈ Ico lo hi, log (b i / b (i + 1)) =
        ∑ i ∈ Ico lo hi, (-log (b (i + 1)) - -log (b i)) := by
      refine sum_congr rfl fun i hi' => ?_
      have hiJ : i < J := lt_of_lt_of_le (mem_Ico.mp hi').2 hhJ
      rw [log_div (hpos i hiJ.le).ne' (hpos (i + 1) hiJ).ne']
      ring
    rw [h1, sum_Ico_sub (fun i => -log (b i)) hlh,
      log_div (hpos lo (hlh.trans hhJ)).ne' hbhi.ne']
    ring
  have hterm : ∀ i ∈ Ico lo hi, |γ / b i - log (b i / b (i + 1))| ≤
      A * C ^ 2 * ((T + ((hi : ℝ) - i)) ^ 2)⁻¹ +
        C ^ 3 / b hi * (ρ ^ i + q ^ (J - i)) := by
    intro i hi'
    have hih : i < hi := (mem_Ico.mp hi').2
    have hiJ : i < J := lt_of_lt_of_le hih hhJ
    obtain ⟨hxH, hxlow, -⟩ := hb i hiJ.le
    obtain ⟨hhalf, hinc⟩ := hstep i hiJ
    set x := b i with hx
    have hx1 : 1 ≤ x := hH.trans hxH
    have hx0 : 0 < x := by linarith
    have hρi : 0 ≤ ρ ^ i := pow_nonneg hρ _
    have hqi : 0 ≤ q ^ (J - i) := pow_nonneg hq _
    have hpow : x ^ (-(3 / 2 : ℝ)) ≤ x⁻¹ := by
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hpow0 : 0 ≤ x ^ (-(3 / 2 : ℝ)) := rpow_nonneg hx0.le _
    -- the increment is bounded
    have hM' : |b (i + 1) - x| ≤ M := by
      have h3 : C * (ρ ^ i + x ^ (-(3 / 2 : ℝ)) + q ^ (J - i)) ≤ C * 3 := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        have h1 : ρ ^ i ≤ 1 := pow_le_one₀ hρ hρ1.le
        have h2 : q ^ (J - i) ≤ 1 := pow_le_one₀ hq hq1.le
        have h4 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
        linarith
      have h5 : γ / (2 * π * x) ≤ γ / (2 * π) := by
        rw [← div_div]
        exact div_le_self hγπ hx1
      have h6 : 0 ≤ γ / (2 * π * x) := by positivity
      have h7 := abs_le.mp (hinc.trans h3)
      rw [abs_le]
      constructor <;> linarith [h7.1, h7.2]
    have hsq : ((b (i + 1) - x) / x) ^ 2 ≤ M ^ 2 / x ^ 2 := by
      rw [div_pow]
      have := pow_le_pow_left₀ (abs_nonneg _) hM' 2
      rw [sq_abs] at this
      gcongr
    have herr : C * (ρ ^ i + x ^ (-(3 / 2 : ℝ)) + q ^ (J - i)) / x ≤
        C / x ^ 2 + C * x⁻¹ * (ρ ^ i + q ^ (J - i)) := by
      have h1 : x ^ (-(3 / 2 : ℝ)) / x ≤ (x ^ 2)⁻¹ := by
        rw [sq, mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hx0.le)
      have h2 := mul_le_mul_of_nonneg_left h1 hC.le
      calc C * (ρ ^ i + x ^ (-(3 / 2 : ℝ)) + q ^ (J - i)) / x
          = C * (x ^ (-(3 / 2 : ℝ)) / x) + C * x⁻¹ * (ρ ^ i + q ^ (J - i)) := by ring
        _ ≤ C * (x ^ 2)⁻¹ + C * x⁻¹ * (ρ ^ i + q ^ (J - i)) := by gcongr
        _ = C / x ^ 2 + C * x⁻¹ * (ρ ^ i + q ^ (J - i)) := by rw [← div_eq_mul_inv]
    -- comparison of `x` with `T + (hi - i)`
    have hsplit : H + ((J - i : ℕ) : ℝ) = T + ((hi : ℝ) - i) := by
      rw [hT, Nat.cast_sub hiJ.le, Nat.cast_sub hhJ]
      ring
    have hgap : (0 : ℝ) ≤ (hi : ℝ) - i := by
      have : (i : ℝ) ≤ hi := by exact_mod_cast hih.le
      linarith
    set a := T + ((hi : ℝ) - i) with ha
    have ha0 : 0 < a := by linarith
    have hax : a ≤ C * x := by
      rw [hsplit, div_le_iff₀ hC] at hxlow
      linarith
    have hxa : x⁻¹ ≤ C * a⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hx0 ha0, one_mul]
      exact hax
    have hxsq : (x ^ 2)⁻¹ ≤ C ^ 2 * (a ^ 2)⁻¹ := by
      rw [← inv_pow, ← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hx0.le) hxa 2
    have hxhi : x⁻¹ ≤ C ^ 2 / b hi := by
      have h1 : a⁻¹ ≤ T⁻¹ := inv_anti₀ hT0 (by linarith)
      calc x⁻¹ ≤ C * a⁻¹ := hxa
        _ ≤ C * (C / b hi) := mul_le_mul_of_nonneg_left (h1.trans hTinv) hC.le
        _ = C ^ 2 / b hi := by ring
    refine (abs_div_sub_log_le hγ hx0 hhalf hinc).trans ?_
    calc γ / (2 * π) / x ^ 2 + C * (ρ ^ i + x ^ (-(3 / 2 : ℝ)) + q ^ (J - i)) / x
          + 2 * ((b (i + 1) - x) / x) ^ 2
        ≤ γ / (2 * π) / x ^ 2 + (C / x ^ 2 + C * x⁻¹ * (ρ ^ i + q ^ (J - i)))
          + 2 * (M ^ 2 / x ^ 2) := by gcongr
      _ = A * (x ^ 2)⁻¹ + C * x⁻¹ * (ρ ^ i + q ^ (J - i)) := by rw [hA]; ring
      _ ≤ A * (C ^ 2 * (a ^ 2)⁻¹) + C * (C ^ 2 / b hi) * (ρ ^ i + q ^ (J - i)) := by
          gcongr
      _ = A * C ^ 2 * (a ^ 2)⁻¹ + C ^ 3 / b hi * (ρ ^ i + q ^ (J - i)) := by ring
  have hgeo : ∑ i ∈ Ico lo hi, ρ ^ i ≤ (1 - ρ)⁻¹ := by
    refine (geom_sum_Ico_le_of_lt_one hρ hρ1).trans ?_
    rw [inv_eq_one_div]
    gcongr
    exact pow_le_one₀ hρ hρ1.le
  calc |γ * (∑ i ∈ Ico lo hi, (b i)⁻¹) - log (b lo / b hi)|
      = |∑ i ∈ Ico lo hi, (γ / b i - log (b i / b (i + 1)))| := by
        rw [htel, mul_sum, sum_sub_distrib]
        simp only [div_eq_mul_inv γ]
    _ ≤ ∑ i ∈ Ico lo hi, |γ / b i - log (b i / b (i + 1))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ico lo hi, (A * C ^ 2 * ((T + ((hi : ℝ) - i)) ^ 2)⁻¹ +
          C ^ 3 / b hi * (ρ ^ i + q ^ (J - i))) := sum_le_sum hterm
    _ = A * C ^ 2 * (∑ i ∈ Ico lo hi, ((T + ((hi : ℝ) - i)) ^ 2)⁻¹) +
          C ^ 3 / b hi * (∑ i ∈ Ico lo hi, ρ ^ i + ∑ i ∈ Ico lo hi, q ^ (J - i)) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    _ ≤ A * C ^ 2 * (C / b hi) + C ^ 3 / b hi * ((1 - ρ)⁻¹ + (1 - q)⁻¹) := by
        gcongr
        · exact (sum_inv_sq_shift_le hT0 hlh).trans hTinv
        · exact sum_pow_sub_le hq hq1 hlh hhJ
    _ = C ^ 3 * (A + (1 - ρ)⁻¹ + (1 - q)⁻¹) / b hi := by ring

end SigmaModel.TiltReciprocalSum
