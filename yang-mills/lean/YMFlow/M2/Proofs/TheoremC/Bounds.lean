module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem C: the real estimates

Two estimates on real numbers for the proof of Theorem t.flow (05:160-162): the sum of (e.yflow) from
`y_0 = β` over a fixed number of steps (`ysum`, the normalising property of the pair), and one step of
(e.flow) from (e.yflow) and (e.gy) (`flow_step`).
-/

public section

namespace YMFlow.M2.Proofs.TheoremC

/-- `1/x² ≤ 1/c²` for `0 < c ≤ x`. -/
theorem one_div_sq_le {x c : ℝ} (hc : 0 < c) (h : c ≤ x) : 1 / x ^ 2 ≤ 1 / c ^ 2 :=
  one_div_le_one_div_of_le (pow_pos hc 2) (pow_le_pow_left₀ hc.le h 2)

/-- `x^{-2} = 1/x²`. -/
theorem zpow_neg_two (x : ℝ) : x ^ (-2 : ℤ) = 1 / x ^ 2 := by
  rw [zpow_neg, one_div]
  norm_cast

/-- One step of the sum of (e.yflow): the error `e_{m+1}` from `e_m`. -/
private theorem ysum_step {A B CY C β y0 y1 : ℝ} (m : ℕ) (hA : 0 ≤ A) (hCY : 0 ≤ CY) (hC : 0 ≤ C)
    (hβ : 1 ≤ β) (hy : β / 4 ≤ y0) (hD : |y1 - y0 + A + B / y0| ≤ CY / y0 ^ 2)
    (he : |y0 - (β - m * A - m * B / β)| ≤ C / β ^ 2) :
    |y1 - (β - ((m + 1 : ℕ) : ℝ) * A - ((m + 1 : ℕ) : ℝ) * B / β)| ≤
      (C + 16 * CY + 4 * |B| * (m * A + m * |B| + C)) / β ^ 2 := by
  have hβ0 : 0 < β := by linarith
  have hy0 : 0 < y0 := by linarith
  set e := y0 - (β - m * A - m * B / β) with he_def
  set D := y1 - y0 + A + B / y0 with hD_def
  have hid : y1 - (β - ((m + 1 : ℕ) : ℝ) * A - ((m + 1 : ℕ) : ℝ) * B / β) =
      e + D + B * ((y0 - β) / (β * y0)) := by
    rw [he_def, hD_def]
    push_cast
    field_simp
    ring
  -- the three terms
  have h1 : |D| ≤ 16 * CY / β ^ 2 := by
    refine hD.trans ?_
    have : CY / y0 ^ 2 ≤ CY / (β / 4) ^ 2 :=
      div_le_div_of_nonneg_left hCY (by positivity) (pow_le_pow_left₀ (by positivity) hy 2)
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have hW : |y0 - β| ≤ m * A + m * |B| + C := by
    have hyβ : y0 - β = e - m * A - m * B / β := by rw [he_def]; ring
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hB : |(m : ℝ) * B / β| ≤ m * |B| := by
      rw [abs_div, abs_mul, abs_of_nonneg hm0, abs_of_pos hβ0]
      exact div_le_of_le_mul₀ hβ0.le (by positivity) (le_mul_of_one_le_right (by positivity) hβ)
    have hCe : |e| ≤ C := he.trans (div_le_self hC (by nlinarith))
    rw [hyβ]
    calc |e - m * A - m * B / β| ≤ |e| + |(m : ℝ) * A| + |(m : ℝ) * B / β| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ C + m * A + m * |B| := by
          rw [abs_of_nonneg (mul_nonneg hm0 hA)]
          linarith
      _ = m * A + m * |B| + C := by ring
  have h2 : |B * ((y0 - β) / (β * y0))| ≤ 4 * |B| * (m * A + m * |B| + C) / β ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hβ0 hy0)]
    have hden : β * (β / 4) ≤ β * y0 := mul_le_mul_of_nonneg_left hy hβ0.le
    calc |B| * (|y0 - β| / (β * y0)) ≤ |B| * ((m * A + m * |B| + C) / (β * (β / 4))) := by
          gcongr
      _ = 4 * |B| * (m * A + m * |B| + C) / β ^ 2 := by field_simp
  rw [hid]
  calc |e + D + B * ((y0 - β) / (β * y0))| ≤ |e| + |D| + |B * ((y0 - β) / (β * y0))| :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ C / β ^ 2 + 16 * CY / β ^ 2 + 4 * |B| * (m * A + m * |B| + C) / β ^ 2 := by gcongr
    _ = (C + 16 * CY + 4 * |B| * (m * A + m * |B| + C)) / β ^ 2 := by ring

/-- **The sum of (e.yflow)** over `m` steps from `y_0 = β`: if `y_k ≥ β/4` and
`|y_{k+1} - y_k + A + B/y_k| ≤ C_Y/y_k²` for `k < m`, then `y_m = β - mA - mB/β + O_m(β^{-2})`. -/
theorem ysum (A B CY : ℝ) (hA : 0 ≤ A) (hCY : 0 ≤ CY) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (y : ℕ → ℝ), 1 ≤ β → y 0 = β →
      (∀ k < m, β / 4 ≤ y k ∧ |y (k + 1) - y k + A + B / y k| ≤ CY / y k ^ 2) →
        |y m - (β - m * A - m * B / β)| ≤ C / β ^ 2 := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun β y _ h0 _ => ?_⟩
    simp [h0]
  | succ m ih =>
    obtain ⟨C, hC, hC'⟩ := ih
    refine ⟨C + 16 * CY + 4 * |B| * (m * A + m * |B| + C), by positivity,
      fun β y hβ h0 hy => ?_⟩
    have he := hC' β y hβ h0 fun k hk => hy k (by omega)
    obtain ⟨hyl, hD⟩ := hy m (by omega)
    exact ysum_step m hA hCY hC hβ hyl hD he

/-- **One step of (e.flow)** from (e.yflow) at `m` and (e.gy) at `m` and `m + 1`
(05:161: `β_m`, `β_{m+1}` comparable, `|g_m - 1/y_m| ≤ Cβ_m^{-4}`, the error `Cβ_m^{-2} ≤ 4Cg_m²`). -/
theorem flow_step {A B CY CG b0 b1 y0 y1 G0 G1 : ℝ} (hCY : 0 < CY) (hb0 : 1 ≤ b0)
    (hb1 : b0 / 2 ≤ b1) (hy0 : b0 / 2 ≤ y0) (hY : |y1 - y0 + A + B / y0| ≤ CY / y0 ^ 2)
    (hG0 : |G0 - y0| ≤ CG * b0 ^ (-2 : ℤ)) (hG1 : |G1 - y1| ≤ CG * b1 ^ (-2 : ℤ))
    (hlo : b0 / 2 ≤ G0) (hhi : G0 ≤ 2 * b0) :
    |G1 - G0 + A + B * (1 / G0)| ≤ (4 * (4 * CY + 5 * |CG| + 4 * |B| * |CG|) + 1) * (1 / G0) ^ 2 := by
  have hb0p : 0 < b0 := by linarith
  have hh : 0 < b0 / 2 := by linarith
  have hy0p : 0 < y0 := by linarith
  have hG0p : 0 < G0 := by linarith
  set P := 1 / b0 ^ 2 with hP
  have hPp : 0 ≤ P := by positivity
  rw [zpow_neg_two] at hG0 hG1
  have hq : 1 / (b0 / 2) ^ 2 = 4 * P := by rw [hP]; field_simp; ring
  -- the four terms
  have t1 : |y1 - y0 + A + B / y0| ≤ 4 * CY * P := by
    refine hY.trans ?_
    have := mul_le_mul_of_nonneg_left (one_div_sq_le hh hy0) hCY.le
    rw [hq] at this
    calc CY / y0 ^ 2 = CY * (1 / y0 ^ 2) := by ring
      _ ≤ CY * (4 * P) := this
      _ = 4 * CY * P := by ring
  have t2 : |G1 - y1| ≤ 4 * |CG| * P := by
    refine hG1.trans ?_
    have := mul_le_mul_of_nonneg_left (one_div_sq_le hh hb1) (abs_nonneg CG)
    rw [hq] at this
    calc CG * (1 / b1 ^ 2) ≤ |CG| * (1 / b1 ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self CG) (by positivity)
      _ ≤ |CG| * (4 * P) := this
      _ = 4 * |CG| * P := by ring
  have t3 : |G0 - y0| ≤ |CG| * P :=
    hG0.trans (mul_le_mul_of_nonneg_right (le_abs_self CG) hPp)
  have t4 : |B * (1 / G0 - 1 / y0)| ≤ 4 * |B| * |CG| * P := by
    have e : B * (1 / G0 - 1 / y0) = B * (y0 - G0) / (G0 * y0) := by field_simp
    rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hG0p hy0p), abs_sub_comm]
    have hden : b0 / 2 * (b0 / 2) ≤ G0 * y0 := mul_le_mul hlo hy0 hh.le hG0p.le
    have hP1 : P ≤ 1 := by
      rw [hP]; exact div_le_one_of_le₀ (one_le_pow₀ hb0) (by positivity)
    calc |B| * |G0 - y0| / (G0 * y0) ≤ |B| * (|CG| * P) / (b0 / 2 * (b0 / 2)) := by
          gcongr
      _ = 4 * |B| * |CG| * P * P := by rw [hP]; field_simp; ring
      _ ≤ 4 * |B| * |CG| * P * 1 := by gcongr
      _ = 4 * |B| * |CG| * P := by ring
  have hsum : |G1 - G0 + A + B * (1 / G0)| ≤ (4 * CY + 5 * |CG| + 4 * |B| * |CG|) * P := by
    have hid : G1 - G0 + A + B * (1 / G0) =
        (y1 - y0 + A + B / y0) + (G1 - y1) - (G0 - y0) + B * (1 / G0 - 1 / y0) := by ring
    rw [hid]
    calc _ ≤ |y1 - y0 + A + B / y0| + |G1 - y1| + |G0 - y0| + |B * (1 / G0 - 1 / y0)| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ 4 * CY * P + 4 * |CG| * P + |CG| * P + 4 * |B| * |CG| * P := by gcongr
      _ = (4 * CY + 5 * |CG| + 4 * |B| * |CG|) * P := by ring
  have hPg : P ≤ 4 * (1 / G0) ^ 2 := by
    have := one_div_sq_le hG0p hhi
    rw [hP]
    calc 1 / b0 ^ 2 = 4 * (1 / (2 * b0) ^ 2) := by field_simp; ring
      _ ≤ 4 * (1 / G0 ^ 2) := by gcongr
      _ = 4 * (1 / G0) ^ 2 := by ring
  have hK : 0 ≤ 4 * CY + 5 * |CG| + 4 * |B| * |CG| := by positivity
  calc _ ≤ (4 * CY + 5 * |CG| + 4 * |B| * |CG|) * P := hsum
    _ ≤ (4 * CY + 5 * |CG| + 4 * |B| * |CG|) * (4 * (1 / G0) ^ 2) := by gcongr
    _ ≤ (4 * (4 * CY + 5 * |CG| + 4 * |B| * |CG|) + 1) * (1 / G0) ^ 2 := by
        nlinarith [sq_nonneg (1 / G0)]

end YMFlow.M2.Proofs.TheoremC
