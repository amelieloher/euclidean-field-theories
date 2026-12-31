module

public import SigmaModel.Defs.FieldLimit.Samples
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The uniform coupling cost and its powers of the window length,
L8173–L8174, L8203, L8223–L8236. -/

public section

namespace SigmaModel.FieldCouplingProof

/-- The bracket budget has order K² S⁸/m if the strong gradient error has
order K S⁴/m. -/
theorem bracket_cost_bound (n : ℕ) (m s K a b c d : ℝ)
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let D := a * K * s ^ 4 / m
    let Q := b * K ^ 2 * s ^ 8
    let C := c * K ^ 2 * s ^ 8 / m
    let U := d / m
    2 * (D * (Real.sqrt (Q + C) + D) + Real.sqrt (Q + C) * D) + 2 * C +
      4 * Real.sqrt n * Q * U ≤
      (2 * (a * (Real.sqrt (b + c) + a) + Real.sqrt (b + c) * a) + 2 * c +
        4 * Real.sqrt n * b * d) * K ^ 2 * s ^ 8 / m := by
  dsimp only
  let z := K * s ^ 4
  have hz : 0 ≤ z := by positivity
  have hm' : 0 < m := by linarith
  have hD : a * z / m ≤ a * z := div_le_self (mul_nonneg ha hz) hm
  have hC : c * z ^ 2 / m ≤ c * z ^ 2 := div_le_self (by positivity) hm
  have hroot : Real.sqrt (b * z ^ 2 + c * z ^ 2 / m) ≤ Real.sqrt (b + c) * z := by
    calc
      _ ≤ Real.sqrt ((b + c) * z ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (add_nonneg hb hc), Real.sqrt_sq hz]
  have hEq : K ^ 2 * s ^ 8 = z ^ 2 := by dsimp [z]; ring
  have hD' : a * K * s ^ 4 / m = a * z / m := by dsimp [z]; ring
  have hQ : b * K ^ 2 * s ^ 8 = b * z ^ 2 := by rw [mul_assoc, hEq]
  have hC' : c * K ^ 2 * s ^ 8 / m = c * z ^ 2 / m := by rw [mul_assoc, hEq]
  rw [hD', hQ, hC']
  calc
    _ ≤ 2 * (a * z / m * (Real.sqrt (b + c) * z + a * z) +
        Real.sqrt (b + c) * z * (a * z / m)) + 2 * (c * z ^ 2 / m) +
          4 * Real.sqrt n * (b * z ^ 2) * (d / m) := by
      gcongr
    _ = _ := by dsimp [z]; ring

/-- Completing the Gaussian bracket costs J^(5/4) S^(9/2)/sqrt(m),
with all dimension and time-horizon factors in a fixed coefficient. -/
theorem mesh_cost_bound (n J : ℕ) (m s K T C : ℝ)
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hK : 0 ≤ K) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (Λ : ℝ) (hbound : Λ ≤ C * K ^ 2 * s ^ 8 / m) :
    2 * Real.sqrt (Real.sqrt ((J + J) * n : ℕ) *
      ((((J + J) * n : ℕ) : ℝ) ^ 2 * Λ * (s + T))) ≤
      (2 * (2 * n : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt (C * (1 + T))) *
        (K * (J : ℝ) ^ (5 / 4 : ℝ) * s ^ (9 / 2 : ℝ) / Real.sqrt m) := by
  let d : ℝ := ((J + J) * n : ℕ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hs' : 0 ≤ s := by linarith
  have hm' : 0 ≤ m := by linarith
  have htime : s + T ≤ (1 + T) * s := by nlinarith [mul_nonneg hT (sub_nonneg.mpr hs)]
  have hprod : Λ * (s + T) ≤ C * (1 + T) * K ^ 2 * s ^ 9 / m := by
    calc
      _ ≤ (C * K ^ 2 * s ^ 8 / m) * ((1 + T) * s) :=
        mul_le_mul hbound htime (by positivity) (by positivity)
      _ = _ := by ring
  have hdim : Real.sqrt (Real.sqrt d * d ^ 2) = d ^ (5 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [← Real.rpow_natCast (x := d) (n := 2), ← Real.rpow_add' hd]
    · rw [← Real.rpow_mul hd]
      norm_num
    · norm_num
  have hpow : Real.sqrt (s ^ 9) = s ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hs']
    norm_num
  change 2 * Real.sqrt (Real.sqrt d * (d ^ 2 * Λ * (s + T))) ≤ _
  calc
    _ ≤ 2 * Real.sqrt (Real.sqrt d * d ^ 2 * (C * (1 + T) * K ^ 2 * s ^ 9 / m)) := by
      rw [show Real.sqrt d * (d ^ 2 * Λ * (s + T)) =
        Real.sqrt d * d ^ 2 * (Λ * (s + T)) by ring]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left hprod (by positivity))) (by norm_num)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), hdim, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity : 0 ≤ C * (1 + T) * K ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ C * (1 + T)), Real.sqrt_sq hK, hpow]
      have he : d = (2 * n : ℝ) * (J : ℝ) := by dsimp [d]; push_cast; ring
      rw [he, Real.mul_rpow (by positivity) (by positivity)]
      ring

theorem log_lower (m : ℝ) (hm : 1 ≤ m) : Real.log 2 ≤ Real.log (2 * m) :=
  Real.log_le_log (by norm_num) (by linarith)

theorem sqrt_log_bound (m : ℝ) (hm : 1 ≤ m) :
    Real.sqrt (Real.log (2 * m)) ≤ (1 + (Real.log 2)⁻¹) * Real.log (2 * m) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := log_lower m hm
  have h₁ : Real.sqrt (Real.log (2 * m)) ≤ Real.log (2 * m) + 1 := by
    nlinarith [Real.sq_sqrt (hlog.le.trans hl), sq_nonneg (Real.sqrt (Real.log (2 * m)) - 1)]
  have h₂ : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * m) := by
    exact (inv_mul_cancel₀ hlog.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hlog.le))
  nlinarith

/-- All additive coupling costs fit the fixed field rate with a constant
depending only on the coefficients and the fixed dimension and horizon. -/
theorem field_cost_sum (n J : ℕ) (m s K T a b c d e : ℝ)
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hK : 1 ≤ K) (hJ : 1 ≤ J) (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let M := K * (J : ℝ) ^ (5 / 4 : ℝ) * s ^ (9 / 2 : ℝ) / Real.sqrt m
    a / m + Real.sqrt ((J * n : ℕ) : ℝ) *
        (b * K * Real.log (2 * m) / Real.sqrt s + c * K / m +
          4 * d * K * s ^ 4 / m + 2 * (s + T) * (d * K * s ^ 4 / m)) +
        e * M + Real.sqrt J * b * K / Real.sqrt s ≤
      (a + Real.sqrt n * (b + c + 4 * d + 2 * (1 + T) * d) +
        e + b / Real.log 2) * fieldCouplingCost m s K J := by
  dsimp only
  let H := K * Real.sqrt J * (Real.log (2 * m) / Real.sqrt s)
  let F := K * Real.sqrt J * (s ^ 5 / m)
  let M := K * (J : ℝ) ^ (5 / 4 : ℝ) * s ^ (9 / 2 : ℝ) / Real.sqrt m
  have hm' : 0 < m := by linarith
  have hs' : 0 < s := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : 0 ≤ Real.log (2 * m) := hlog.le.trans (log_lower m hm)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hsqrtJ : 1 ≤ Real.sqrt J := by exact Real.one_le_sqrt.mpr hJ'
  have hss : 1 ≤ s ^ 5 := one_le_pow₀ hs
  have hKJ : 1 ≤ K * Real.sqrt J := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hsqrtJ)]
  have ha₁ : a / m ≤ a * F := by
    dsimp [F]
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hm'.le
    have hprod : 1 ≤ K * Real.sqrt J * s ^ 5 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hKJ) (sub_nonneg.mpr hss)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hprod)]
  have ht₁ : s + T ≤ (1 + T) * s := by nlinarith [mul_nonneg hT (sub_nonneg.mpr hs)]
  have hpow : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
  have hE : c * K / m + 4 * d * K * s ^ 4 / m + 2 * (s + T) * (d * K * s ^ 4 / m) ≤
      (c + 4 * d + 2 * (1 + T) * d) * K * s ^ 5 / m := by
    calc
      _ ≤ c * K * s ^ 5 / m + 4 * d * K * s ^ 5 / m +
          2 * ((1 + T) * s) * (d * K * s ^ 4 / m) := by
        apply add_le_add
        · apply add_le_add
          · exact div_le_div_of_nonneg_right
              (by simpa using mul_le_mul_of_nonneg_left hss (mul_nonneg hc (by linarith))) hm'.le
          · exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by positivity)) hm'.le
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₁ (by norm_num))
            (by positivity)
      _ = _ := by ring
  have hY : Real.sqrt ((J * n : ℕ) : ℝ) *
        (b * K * Real.log (2 * m) / Real.sqrt s + c * K / m +
          4 * d * K * s ^ 4 / m + 2 * (s + T) * (d * K * s ^ 4 / m)) ≤
      Real.sqrt n * (b * H + (c + 4 * d + 2 * (1 + T) * d) * F) := by
    calc
      _ ≤ Real.sqrt ((J * n : ℕ) : ℝ) *
          (b * K * Real.log (2 * m) / Real.sqrt s +
            (c + 4 * d + 2 * (1 + T) * d) * K * s ^ 5 / m) := by
        exact mul_le_mul_of_nonneg_left (by linarith only [hE]) (Real.sqrt_nonneg _)
      _ = _ := by rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg J)]; dsimp [H, F]; ring
  have htail : Real.sqrt J * b * K / Real.sqrt s ≤ (b / Real.log 2) * H := by
    have hh : 1 ≤ Real.log (2 * m) / Real.log 2 :=
      (le_div_iff₀ hlog).mpr (by simpa using log_lower m hm)
    calc
      _ ≤ (Real.sqrt J * b * K / Real.sqrt s) * (Real.log (2 * m) / Real.log 2) :=
        le_mul_of_one_le_right (by positivity) hh
      _ = _ := by dsimp [H]; ring
  have hcost : fieldCouplingCost m s K J = H + F + M := by
    unfold fieldCouplingCost
    dsimp [H, F, M]
    ring
  rw [hcost]
  change a / m + _ + e * M + _ ≤ _
  have hcoef : 0 ≤ c + 4 * d + 2 * (1 + T) * d := by positivity
  nlinarith only [ha₁, hY, htail, mul_nonneg ha hH, mul_nonneg ha hM,
    mul_nonneg (Real.sqrt_nonneg n) (mul_nonneg hb hF),
    mul_nonneg (Real.sqrt_nonneg n) (mul_nonneg hb hM),
    mul_nonneg (Real.sqrt_nonneg n) (mul_nonneg hcoef hH),
    mul_nonneg (Real.sqrt_nonneg n) (mul_nonneg hcoef hM),
    mul_nonneg he hH, mul_nonneg he hF,
    mul_nonneg (div_nonneg hb hlog.le) hF, mul_nonneg (div_nonneg hb hlog.le) hM]

end SigmaModel.FieldCouplingProof
