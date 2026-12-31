module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Short attachments: elementary real inequalities

Auxiliary lemmas of the proof of Lemma 9.7: the
choice of the dyadic index `i` with `4^i ≤ x < 4^{i+1}`, the size of `N = s⁴` against `s`, and the
logarithmic bound `I_i ≤ log(s/a) + C`.
-/

namespace KPZ

namespace AttachArith

/-- A real `x ≥ 1` lies in some `[4^i, 4^{i+1})`. -/
public lemma exists_index (x : ℝ) (hx : 1 ≤ x) : ∃ i : ℕ, (4 : ℝ) ^ i ≤ x ∧ x < (4 : ℝ) ^ (i + 1) := by
  have hf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  refine ⟨Nat.log 4 ⌊x⌋₊, ?_, ?_⟩
  · calc (4 : ℝ) ^ Nat.log 4 ⌊x⌋₊ = ((4 ^ Nat.log 4 ⌊x⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 4 (by omega)
      _ ≤ x := Nat.floor_le (by linarith)
  · have h1 : ⌊x⌋₊ < 4 ^ (Nat.log 4 ⌊x⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ ≤ ((4 ^ (Nat.log 4 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; rfl

/-- `(s⁴)^{3/5} ≤ s³` for `s ≥ 1`. -/
public lemma rpow_four_le (s : ℝ) (hs : 1 ≤ s) : (s ^ 4) ^ (3 / 5 : ℝ) ≤ s ^ 3 := by
  have h0 : (0 : ℝ) ≤ s := by linarith
  have h1 : (s ^ 4) ^ (3 / 5 : ℝ) = s ^ ((4 : ℝ) * (3 / 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [h1]
  calc s ^ ((4 : ℝ) * (3 / 5)) ≤ s ^ ((3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    _ = s ^ 3 := Real.rpow_natCast s 3

/-- The information hypothesis of Lemma 9.5(ii) holds for all `i` once `s` is large:
`r log(2 + 4^{-i} N A) ≤ N` for `N = s⁴`, `0 ≤ r ≤ s`, `A ≤ C_B s³` (`N^{3/5} ≤ s³`). -/
public lemma log_cond (CB s r x A : ℝ) (hCB : 0 < CB) (hs3 : 3 ≤ s)
    (hsL : Real.log (2 + CB) ≤ s) (hrs : r ≤ s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hA0 : 0 ≤ A) (hA : A ≤ CB * s ^ 3) :
    r * Real.log (2 + x * s ^ 4 * A) ≤ s ^ 4 := by
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hpos : 0 < s ^ 4 := by positivity
  have h1 : x * s ^ 4 * A ≤ CB * s ^ 7 := by
    calc x * s ^ 4 * A ≤ 1 * s ^ 4 * (CB * s ^ 3) := by
          apply mul_le_mul (mul_le_mul hx1 le_rfl hpos.le (by norm_num)) _ hA0 (by positivity)
          exact hA
      _ = CB * s ^ 7 := by ring
  have h2 : 2 + x * s ^ 4 * A ≤ (2 + CB) * s ^ 7 := by
    have : (1 : ℝ) ≤ s ^ 7 := one_le_pow₀ hs1
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 + x * s ^ 4 * A) :=
    Real.log_nonneg (by nlinarith [mul_nonneg (mul_nonneg hx0 hpos.le) hA0])
  have h3 : Real.log (2 + x * s ^ 4 * A) ≤ 8 * s := by
    calc Real.log (2 + x * s ^ 4 * A) ≤ Real.log ((2 + CB) * s ^ 7) :=
          Real.log_le_log (by positivity) h2
      _ = Real.log (2 + CB) + 7 * Real.log s := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
      _ ≤ s + 7 * s := by
          have := Real.log_le_self hs0.le
          linarith
      _ = 8 * s := by ring
  calc r * Real.log (2 + x * s ^ 4 * A) ≤ s * (8 * s) :=
        mul_le_mul hrs h3 hlog0 hs0.le
    _ ≤ s ^ 4 := by
        have h8 : 8 ≤ s ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg s)]

/-- The bound `CS + log(1 + 4^{-i} msd) ≤ log(s/a) + C` for `4^i ≥ θab/16` and `msd ≤ CT r b`
(the proof of Lemma 9.7). -/
public lemma info_arith (θ a b s r CT CS msd t : ℝ) (hθ : 0 < θ) (ha : 0 < a) (hb : 0 < b)
    (hCT : 0 < CT) (has : a ≤ s) (hrs : r ≤ s) (hmsd0 : 0 ≤ msd) (hmsd : msd ≤ CT * r * b)
    (ht : θ * a * b / 16 ≤ t) :
    CS + Real.log (1 + t⁻¹ * msd) ≤ Real.log (s / a) + (CS + Real.log (1 + 16 * CT / θ)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hs0 : 0 < s := lt_of_lt_of_le ha has
  have hy1 : 1 ≤ s / a := by rw [le_div_iff₀ ha]; linarith
  have hK : 0 < 16 * CT / θ := by positivity
  have hx : t⁻¹ * msd ≤ 16 * CT / θ * (s / a) := by
    rw [inv_mul_le_iff₀ ht0]
    have e : CT * s * b ≤ t * (16 * CT / θ * (s / a)) := by
      have hKy : 0 ≤ 16 * CT / θ * (s / a) := by positivity
      calc CT * s * b = θ * a * b / 16 * (16 * CT / θ * (s / a)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right ht hKy
    have : CT * r * b ≤ CT * s * b := by
      have := mul_le_mul_of_nonneg_left hrs hCT.le
      exact mul_le_mul_of_nonneg_right this hb.le
    linarith
  have h1 : 1 + t⁻¹ * msd ≤ (1 + 16 * CT / θ) * (s / a) := by nlinarith
  have h2 : Real.log (1 + t⁻¹ * msd) ≤ Real.log ((1 + 16 * CT / θ) * (s / a)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity)] at h2
  linarith

/-- `B_N r / N ≤ C_B + 4` and `log N + B_N r/N ≤ (8 + C_B) log s` for `N = s⁴` and
`B_N = M + log N`, `M ≤ C_B s³` (the proof of Lemma 9.7). -/
public lemma bn_arith (CB s r M N : ℝ) (hCB : 0 < CB) (hs3 : 3 ≤ s) (hrs : r ≤ s) (hr0 : 0 < r)
    (hM : M ≤ CB * s ^ 3) (hN : N = s ^ 4) (hlog1 : 1 ≤ Real.log s) (hlogN : Real.log N = 4 * Real.log s) :
    (M + Real.log N) * r / N ≤ CB + 4 ∧
      Real.log N + (M + Real.log N) * r / N ≤ (8 + CB) * Real.log s := by
  have hs0 : 0 < s := by linarith
  have hlogs : Real.log s ≤ s := Real.log_le_self hs0.le
  have hNpos : 0 < N := by rw [hN]; positivity
  have hbn : (M + Real.log N) * r / N ≤ CB + 4 := by
    rw [div_le_iff₀ hNpos]
    have h0 : M + Real.log N ≤ CB * s ^ 3 + 4 * s := by rw [hlogN]; linarith
    have hX : 0 ≤ CB * s ^ 3 + 4 * s := by positivity
    calc (M + Real.log N) * r ≤ (CB * s ^ 3 + 4 * s) * s := mul_le_mul h0 hrs hr0.le hX
      _ ≤ (CB + 4) * N := by
          rw [hN]
          have : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ s ^ 2)]
  refine ⟨hbn, ?_⟩
  rw [hlogN]
  rw [hlogN] at hbn
  nlinarith

end AttachArith

end KPZ
