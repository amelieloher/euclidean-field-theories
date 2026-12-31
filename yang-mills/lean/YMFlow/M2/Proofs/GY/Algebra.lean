module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# x.gy, the algebra: the expansion of `β/√Q` to order `β⁻²`

`Q = 1 + 2ax + px² + rx³` (`x = β⁻¹`) is `β²var_m/v̄_{m,0}`; the expansion of `Q^{-1/2}` to second order and the
identity of the normalising numbers (e.normalising) give `|1/g_m - y_m| ≤ C x²` (05:150-158).
-/

public section

namespace YMFlow.M2.Proofs.GY

/-- `|(1+y)^{-1/2} - (1 - y/2 + 3y²/8)| ≤ 2|y|³` for `|y| ≤ 1/2`. -/
theorem inv_sqrt_expand {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |(Real.sqrt (1 + y))⁻¹ - (1 - y / 2 + 3 * y ^ 2 / 8)| ≤ 2 * |y| ^ 3 := by
  have hy1 := (abs_le.mp hy).1
  have hy2 := (abs_le.mp hy).2
  set s := Real.sqrt (1 + y) with hsdef
  set z := 1 - y / 2 + 3 * y ^ 2 / 8 with hzdef
  have hs2 : s ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 1 / 2 < s := by nlinarith
  have hz : 0 < z := by nlinarith
  have hsi : s * s⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have e1 : s * (1 + s * z) * (s⁻¹ - z) = -(y ^ 3 * (5 / 8 - 15 * y / 64 + 9 * y ^ 2 / 64)) := by
    linear_combination (1 + s * z) * hsi + (-z ^ 2) * hs2
  have hD : 1 / 2 ≤ s * (1 + s * z) := by nlinarith [mul_pos (by linarith : (0 : ℝ) < s) hz]
  have hp : |5 / 8 - 15 * y / 64 + 9 * y ^ 2 / 64| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have e2 : s * (1 + s * z) * |s⁻¹ - z| ≤ |y| ^ 3 := by
    have h := congrArg abs e1
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < s * (1 + s * z)), abs_neg, abs_mul,
      abs_pow] at h
    rw [h]
    calc |y| ^ 3 * |5 / 8 - 15 * y / 64 + 9 * y ^ 2 / 64| ≤ |y| ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = |y| ^ 3 := mul_one _
  have hu := abs_nonneg (s⁻¹ - z)
  nlinarith

/-- The bound `|y| ≤ 4Λx` for `y = 2ax + px² + rx³`. -/
theorem abs_y_le {x Λ a p r : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ha : |a| ≤ Λ) (hp : |p| ≤ Λ)
    (hr : |r| ≤ Λ) : |2 * a * x + p * x ^ 2 + r * x ^ 3| ≤ 4 * Λ * x := by
  have hΛ : 0 ≤ Λ := (abs_nonneg a).trans ha
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hx3 : x ^ 3 ≤ x := by nlinarith
  have h1 : |2 * a * x| ≤ 2 * Λ * x := by
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_two]; nlinarith [abs_nonneg a]
  have h2 : |p * x ^ 2| ≤ Λ * x := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < x ^ 2)]; nlinarith [abs_nonneg p]
  have h3 : |r * x ^ 3| ≤ Λ * x := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < x ^ 3)]; nlinarith [abs_nonneg r]
  calc |2 * a * x + p * x ^ 2 + r * x ^ 3| ≤ |2 * a * x + p * x ^ 2| + |r * x ^ 3| := abs_add_le _ _
    _ ≤ |2 * a * x| + |p * x ^ 2| + |r * x ^ 3| := by gcongr; exact abs_add_le _ _
    _ ≤ 4 * Λ * x := by linarith

/-- The second order coefficient `w = 1 - ax + kx²`, `k = 3a²/2 - p/2`, against `1 - y/2 + 3y²/8`. -/
theorem abs_w_sub_z_le {x Λ a p r : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hΛ : 1 ≤ Λ) (ha : |a| ≤ Λ)
    (hp : |p| ≤ Λ) (hr : |r| ≤ Λ) :
    |(1 - a * x + (3 * a ^ 2 / 2 - p / 2) * x ^ 2) -
        (1 - (2 * a * x + p * x ^ 2 + r * x ^ 3) / 2 +
          3 * (2 * a * x + p * x ^ 2 + r * x ^ 3) ^ 2 / 8)| ≤ 6 * Λ ^ 2 * x ^ 3 := by
  have e : (1 - a * x + (3 * a ^ 2 / 2 - p / 2) * x ^ 2) -
      (1 - (2 * a * x + p * x ^ 2 + r * x ^ 3) / 2 +
        3 * (2 * a * x + p * x ^ 2 + r * x ^ 3) ^ 2 / 8) =
      x ^ 3 * (r / 2 - 3 / 8 * ((p + r * x) * (4 * a + p * x + r * x ^ 2))) := by ring
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have b1 : |p + r * x| ≤ 2 * Λ := by
    calc |p + r * x| ≤ |p| + |r * x| := abs_add_le _ _
      _ ≤ Λ + Λ := by
          gcongr; rw [abs_mul, abs_of_pos hx]; nlinarith [abs_nonneg r]
      _ = 2 * Λ := by ring
  have b2 : |4 * a + p * x + r * x ^ 2| ≤ 6 * Λ := by
    calc |4 * a + p * x + r * x ^ 2| ≤ |4 * a + p * x| + |r * x ^ 2| := abs_add_le _ _
      _ ≤ |4 * a| + |p * x| + |r * x ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ 4 * Λ + Λ + Λ := by
          gcongr
          · rw [abs_mul]; norm_num; exact ha
          · rw [abs_mul, abs_of_pos hx]; nlinarith [abs_nonneg p]
          · rw [abs_mul, abs_of_pos (by positivity : 0 < x ^ 2)]; nlinarith [abs_nonneg r]
      _ = 6 * Λ := by ring
  have b3 : |(p + r * x) * (4 * a + p * x + r * x ^ 2)| ≤ 12 * Λ ^ 2 := by
    rw [abs_mul]
    calc |p + r * x| * |4 * a + p * x + r * x ^ 2| ≤ (2 * Λ) * (6 * Λ) :=
          mul_le_mul b1 b2 (abs_nonneg _) (by linarith)
      _ = 12 * Λ ^ 2 := by ring
  have b4 : |r / 2 - 3 / 8 * ((p + r * x) * (4 * a + p * x + r * x ^ 2))| ≤ 6 * Λ ^ 2 := by
    calc _ ≤ |r / 2| + |3 / 8 * ((p + r * x) * (4 * a + p * x + r * x ^ 2))| := abs_sub _ _
      _ ≤ Λ / 2 + 3 / 8 * (12 * Λ ^ 2) := by
          gcongr
          · rw [abs_div, abs_two]; linarith
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]; gcongr
      _ ≤ 6 * Λ ^ 2 := by nlinarith
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < x ^ 3)]
  calc x ^ 3 * _ ≤ x ^ 3 * (6 * Λ ^ 2) := mul_le_mul_of_nonneg_left b4 (by positivity)
    _ = 6 * Λ ^ 2 * x ^ 3 := by ring

/-- **The core of x.gy** (05:150-158): with `x = β⁻¹`, `Q = 1 + 2ax + px² + rx³`, `T = β Q^{-1/2}`
(`= σ_m cgm_{*,m}^{1/2}`) and `c' = s' - (3a²/2 - p/2)`, `T + (s + a) + c'/T` is
`β + s + s'/β` up to `(128Λ³ + 6Λ² + 4Λ|c'|) x²`. -/
theorem core {x Λ a p r s s' c' T : ℝ} (hx : 0 < x) (hΛ : 1 ≤ Λ) (hxΛ : 8 * Λ * x ≤ 1)
    (ha : |a| ≤ Λ) (hp : |p| ≤ Λ) (hr : |r| ≤ Λ) (hc' : c' = s' - (3 * a ^ 2 / 2 - p / 2))
    (hT : T = x⁻¹ * (Real.sqrt (1 + (2 * a * x + p * x ^ 2 + r * x ^ 3)))⁻¹) :
    |T + (s + a) + c' / T - (x⁻¹ + s + s' * x)| ≤
      (128 * Λ ^ 3 + 6 * Λ ^ 2 + 4 * Λ * |c'|) * x ^ 2 := by
  have hx1 : x ≤ 1 := by nlinarith
  set y := 2 * a * x + p * x ^ 2 + r * x ^ 3 with hydef
  have hyb : |y| ≤ 4 * Λ * x := abs_y_le hx hx1 ha hp hr
  have hy12 : |y| ≤ 1 / 2 := by linarith
  have hy1 := (abs_le.mp hy12).1
  set sQ := Real.sqrt (1 + y) with hsQ
  have hsQ2 : sQ ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hsQ0 : 0 < sQ := Real.sqrt_pos.mpr (by linarith)
  have E1 : |sQ⁻¹ - (1 - y / 2 + 3 * y ^ 2 / 8)| ≤ 128 * Λ ^ 3 * x ^ 3 := by
    refine (inv_sqrt_expand hy12).trans ?_
    have := pow_le_pow_left₀ (abs_nonneg y) hyb 3
    nlinarith
  have E2 := abs_w_sub_z_le hx hx1 hΛ ha hp hr
  rw [← hydef] at E2
  have E3 : |sQ - 1| ≤ 4 * Λ * x := by
    have h : (sQ - 1) * (sQ + 1) = y := by linear_combination hsQ2
    have h' : |sQ - 1| * (sQ + 1) = |y| := by
      rw [← h, abs_mul, abs_of_pos (by linarith : 0 < sQ + 1)]
    nlinarith [abs_nonneg (sQ - 1)]
  have key : T + (s + a) + c' / T - (x⁻¹ + s + s' * x) =
      x⁻¹ * (sQ⁻¹ - (1 - a * x + (3 * a ^ 2 / 2 - p / 2) * x ^ 2)) + c' * x * (sQ - 1) := by
    rw [hT, hc']
    field_simp
    ring
  have E4 : |sQ⁻¹ - (1 - a * x + (3 * a ^ 2 / 2 - p / 2) * x ^ 2)| ≤
      (128 * Λ ^ 3 + 6 * Λ ^ 2) * x ^ 3 := by
    have := abs_sub_le sQ⁻¹ (1 - y / 2 + 3 * y ^ 2 / 8) (1 - a * x + (3 * a ^ 2 / 2 - p / 2) * x ^ 2)
    rw [abs_sub_comm (1 - y / 2 + 3 * y ^ 2 / 8)] at this
    linarith
  rw [key]
  have hxi : x⁻¹ * x ^ 3 = x ^ 2 := by field_simp
  calc |x⁻¹ * (sQ⁻¹ - (1 - a * x + (3 * a ^ 2 / 2 - p / 2) * x ^ 2)) + c' * x * (sQ - 1)|
      ≤ |x⁻¹ * (sQ⁻¹ - (1 - a * x + (3 * a ^ 2 / 2 - p / 2) * x ^ 2))| + |c' * x * (sQ - 1)| :=
        abs_add_le _ _
    _ ≤ x⁻¹ * ((128 * Λ ^ 3 + 6 * Λ ^ 2) * x ^ 3) + |c'| * x * (4 * Λ * x) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hx), abs_of_pos hx]
        gcongr
    _ = (128 * Λ ^ 3 + 6 * Λ ^ 2 + 4 * Λ * |c'|) * x ^ 2 := by
        rw [show x⁻¹ * ((128 * Λ ^ 3 + 6 * Λ ^ 2) * x ^ 3) = (128 * Λ ^ 3 + 6 * Λ ^ 2) * (x⁻¹ * x ^ 3)
          by ring, hxi]
        ring

/-- `σ_m cgm_{*,m}^{1/2} = √v̄₀ √(var⁻¹)` is `β Q^{-1/2}`, `Q = β²var/v̄₀` written as `1 + 2ax + px² + rx³`
with `a = v̄₁/(2v̄₀)`, `p = v̄₂/v̄₀` and the remainder `r` of (e.covexp). -/
theorem T_eq {v0 v1 v2 var β : ℝ} (hv0 : 0 < v0) (hvar : 0 < var) (hβ : 0 < β) :
    Real.sqrt v0 * Real.sqrt var⁻¹ =
      β⁻¹⁻¹ * (Real.sqrt (1 + (2 * (v1 / (2 * v0)) * β⁻¹ + v2 / v0 * β⁻¹ ^ 2 +
        (β ^ 2 * var - (v0 + v1 * β⁻¹ + v2 * β⁻¹ ^ 2)) / (v0 * β⁻¹ ^ 3) * β⁻¹ ^ 3)))⁻¹ := by
  have hQ : 1 + (2 * (v1 / (2 * v0)) * β⁻¹ + v2 / v0 * β⁻¹ ^ 2 +
      (β ^ 2 * var - (v0 + v1 * β⁻¹ + v2 * β⁻¹ ^ 2)) / (v0 * β⁻¹ ^ 3) * β⁻¹ ^ 3) =
      β ^ 2 * var / v0 := by
    field_simp
    ring
  rw [hQ, Real.sqrt_div' _ hv0.le, Real.sqrt_mul' _ hvar.le, Real.sqrt_sq hβ.le, Real.sqrt_inv,
    inv_inv]
  have h1 : 0 < Real.sqrt v0 := Real.sqrt_pos.mpr hv0
  have h2 : 0 < Real.sqrt var := Real.sqrt_pos.mpr hvar
  field_simp

/-- From `|g - y| ≤ C x²` with `y = β + s + s'x`, `x = β⁻¹`, and `β` large: `β/2 ≤ g ≤ 2β`. -/
theorem half_le_of_close {x s s' g Cg B B' : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hg : |g - (x⁻¹ + s + s' * x)| ≤ Cg * x ^ 2) (hCg : 0 ≤ Cg) (hs : |s| ≤ B) (hs' : |s'| ≤ B')
    (hbig : 2 * (Cg + B + B') ≤ x⁻¹) : x⁻¹ / 2 ≤ g ∧ g ≤ 2 * x⁻¹ := by
  have hx2 : Cg * x ^ 2 ≤ Cg := by
    have : x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsx : |s' * x| ≤ B' := by
    rw [abs_mul, abs_of_pos hx]
    nlinarith [abs_nonneg s']
  have h1 := abs_le.mp hg
  have h2 := abs_le.mp hs
  have h3 := abs_le.mp hsx
  constructor <;> nlinarith

/-- The coefficients `a = v̄₁/(2v̄₀)`, `p = v̄₂/v̄₀` and the remainder `r` of (e.covexp) are bounded by `Λ`. -/
private theorem coef_bounds {v₀ v0 v1 v2 var β x Cc A1 A2 Λ : ℝ} (hv₀ : 0 < v₀) (hv0 : v₀ ≤ v0)
    (hx0 : 0 < x) (hA1 : |v1| ≤ A1) (hA2 : |v2| ≤ A2)
    (hcov : |β ^ 2 * var - (v0 + v1 * x + v2 * x ^ 2)| ≤ Cc * x ^ 3)
    (hΛ : Λ = 1 + (A1 + A2 + |Cc|) / v₀) :
    1 ≤ Λ ∧ |v1 / (2 * v0)| ≤ Λ ∧ |v2 / v0| ≤ Λ ∧
      |(β ^ 2 * var - (v0 + v1 * x + v2 * x ^ 2)) / (v0 * x ^ 3)| ≤ Λ := by
  have hv0p : 0 < v0 := hv₀.trans_le hv0
  have hA : 0 ≤ A1 + A2 + |Cc| := by linarith [abs_nonneg v1, abs_nonneg v2, abs_nonneg Cc]
  have hq : 0 ≤ (A1 + A2 + |Cc|) / v₀ := div_nonneg hA hv₀.le
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; linarith
  have hΛv : Λ * v₀ = v₀ + (A1 + A2 + |Cc|) := by rw [hΛ]; field_simp
  have hΛv0 : Λ * v₀ ≤ Λ * v0 := mul_le_mul_of_nonneg_left hv0 (by linarith)
  have hAv : |v1| + |v2| + |Cc| ≤ Λ * v0 := by linarith
  refine ⟨hΛ1, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * v0), div_le_iff₀ (by linarith)]
    have : Λ * v0 ≤ Λ * (2 * v0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [abs_nonneg v2, abs_nonneg Cc]
  · rw [abs_div, abs_of_pos hv0p, div_le_iff₀ hv0p]
    linarith [abs_nonneg v1, abs_nonneg Cc]
  · have hx3 : 0 < v0 * x ^ 3 := by positivity
    rw [abs_div, abs_of_pos hx3, div_le_iff₀ hx3]
    have h1 : Cc * x ^ 3 ≤ |Cc| * x ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self Cc) (by positivity)
    have h2 : |Cc| * x ^ 3 ≤ (Λ * v0) * x ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg v1, abs_nonneg v2]) (by positivity)
    calc _ ≤ Cc * x ^ 3 := hcov
      _ ≤ (Λ * v0) * x ^ 3 := h1.trans h2
      _ = Λ * (v0 * x ^ 3) := by ring

/-- The bounds of `s_m = c_m - a` and `s'_m = c'_m + (3a²/2 - p/2)`. -/
private theorem s_bounds {a p Λ Bc Bc' s s' c c' : ℝ} (hΛ1 : 1 ≤ Λ) (ha : |a| ≤ Λ) (hp : |p| ≤ Λ)
    (hc : |c| ≤ Bc) (hc'b : |c'| ≤ Bc') (hcs : c = s + a)
    (hcs' : c' = s' - (3 * a ^ 2 / 2 - p / 2)) : |s| ≤ Bc + Λ ∧ |s'| ≤ Bc' + 2 * Λ ^ 2 := by
  have hΛ : 0 ≤ Λ := (abs_nonneg a).trans ha
  constructor
  · have : s = c - a := by rw [hcs]; ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  · have : s' = c' + (3 * a ^ 2 / 2 - p / 2) := by rw [hcs']; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have hsq : a ^ 2 ≤ Λ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hk : |3 * a ^ 2 / 2 - p / 2| ≤ 2 * Λ ^ 2 := by
      have := abs_le.mp hp
      have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
    linarith

/-- **One level** (05:150-158), in real numbers: `v0 = v̄_{m,0} ≥ v₀ > 0`, `|v̄_{m,1}| ≤ A1`, `|v̄_{m,2}| ≤ A2`,
`c = c_m`, `c' = c'_m` of (e.normalising) with `|c| ≤ Bc`, `|c'| ≤ Bc'`, the bound (e.covexp) with `q = 2`
and constant `Cc`, and `β = β_m` above the floor. Then `g = √v0 √(var⁻¹) + c + c'/(√v0 √(var⁻¹))` (`= 1/g_m`)
satisfies (e.gy) with `C` and `β/2 ≤ g ≤ 2β`. -/
theorem level {v₀ v0 v1 v2 var β Cc A1 A2 Bc Bc' Λ C s s' c c' : ℝ} (hv₀ : 0 < v₀) (hv0 : v₀ ≤ v0)
    (hvar : 0 < var) (hβ : 0 < β) (hA1 : |v1| ≤ A1) (hA2 : |v2| ≤ A2) (hc : |c| ≤ Bc)
    (hc'b : |c'| ≤ Bc') (hcs : c = s + v1 / (2 * v0))
    (hcs' : c' = s' - 3 * v1 ^ 2 / (8 * v0 ^ 2) + v2 / (2 * v0))
    (hcov : |β ^ 2 * var - (v0 + v1 * β⁻¹ + v2 * β⁻¹ ^ 2)| ≤ Cc * β⁻¹ ^ 3)
    (hΛ : Λ = 1 + (A1 + A2 + |Cc|) / v₀) (hC : C = 128 * Λ ^ 3 + 6 * Λ ^ 2 + 4 * Λ * Bc')
    (hbig : 8 * Λ + 2 * (C + (Bc + Λ) + (Bc' + 2 * Λ ^ 2)) ≤ β) :
    |Real.sqrt v0 * Real.sqrt var⁻¹ + c + c' / (Real.sqrt v0 * Real.sqrt var⁻¹) -
        (β + s + s' / β)| ≤ C * β⁻¹ ^ 2 ∧
      β / 2 ≤ Real.sqrt v0 * Real.sqrt var⁻¹ + c + c' / (Real.sqrt v0 * Real.sqrt var⁻¹) ∧
      Real.sqrt v0 * Real.sqrt var⁻¹ + c + c' / (Real.sqrt v0 * Real.sqrt var⁻¹) ≤ 2 * β := by
  have hv0p : 0 < v0 := hv₀.trans_le hv0
  have hx0 : 0 < β⁻¹ := inv_pos.mpr hβ
  obtain ⟨hΛ1, ha, hp, hr⟩ := coef_bounds hv₀ hv0 hx0 hA1 hA2 hcov hΛ
  have hBc' : 0 ≤ Bc' := (abs_nonneg c').trans hc'b
  have hBc : 0 ≤ Bc := (abs_nonneg c).trans hc
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have h8 : 8 * Λ ≤ β := by nlinarith [sq_nonneg Λ]
  have hxΛ : 8 * Λ * β⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hβ]; linarith
  have hcs'' : c' = s' - (3 * (v1 / (2 * v0)) ^ 2 / 2 - v2 / v0 / 2) := by
    rw [hcs']; field_simp; ring
  have hT := T_eq (v1 := v1) (v2 := v2) hv0p hvar hβ
  have key := core (s := s) hx0 hΛ1 hxΛ ha hp hr hcs'' hT
  rw [← hcs, inv_inv, ← div_eq_mul_inv] at key
  have h4 : 4 * Λ * |c'| ≤ 4 * Λ * Bc' := mul_le_mul_of_nonneg_left hc'b (by linarith)
  have hgy : |Real.sqrt v0 * Real.sqrt var⁻¹ + c + c' / (Real.sqrt v0 * Real.sqrt var⁻¹) -
      (β + s + s' / β)| ≤ C * β⁻¹ ^ 2 := by
    refine key.trans ?_
    rw [hC]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine ⟨hgy, ?_⟩
  obtain ⟨hs, hs'⟩ := s_bounds hΛ1 ha hp hc hc'b hcs hcs''
  have hy : β + s + s' / β = β⁻¹⁻¹ + s + s' * β⁻¹ := by rw [inv_inv, div_eq_mul_inv]
  rw [hy] at hgy
  have hx1 : β⁻¹ ≤ 1 := by rw [inv_le_one₀ hβ]; linarith
  have := half_le_of_close hx0 hx1 hgy hC0 hs hs' (by rw [inv_inv]; linarith)
  rwa [inv_inv] at this

end YMFlow.M2.Proofs.GY
