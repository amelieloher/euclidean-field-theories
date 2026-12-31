module

public import SigmaModel.Proofs.FieldLimit.ValueApprox.LevelZero
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # FieldValueApprox (L7947–L7952)

The remaining-strength rounding error and the terminal amplitude cost.
-/

public section

namespace SigmaModel.FieldValueProof

open Real

/-- Uniform scalar estimates at the terminal scale, including the rounding error. -/
theorem terminal_coefficients (n : ℕ) (hn : 3 ≤ n) (L : ℕ) (hL : 4 ≤ L)
    (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β B b m : ℝ), 0 < β → 1 ≤ B → B ≤ b → 1 ≤ m →
      b - B ≤ C * log (2 * m) → m ≤ (L : ℝ) * B ^ (1 / 6 : ℝ) →
      let a := sqrt (β / mobilityScale n β B) * mobAmplitude n β b
      0 ≤ a ∧ a / b ≤ K / m ∧ sqrt b / b ≤ K / m ∧
        |a - sqrt b| ≤ K / m := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let κ := ((n : ℝ) - 2)⁻¹ / 2
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 := by
    dsimp [κ]
    linarith [inv_le_one_of_one_le₀ (show 1 ≤ (n : ℝ) - 2 by linarith)]
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  let D := 1 + 2 * C * (L : ℝ)
  let K := D * L + L + 2 * C * D * (L : ℝ) ^ 2
  have hD : 1 ≤ D := by dsimp [D]; nlinarith
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro β B b m hβ hB hBb hm hgap hmesh a
  have hBp : 0 < B := by linarith
  have hbp : 0 < b := hBp.trans_le hBb
  have hb1 : 1 ≤ b := hB.trans hBb
  have hmp : 0 < m := by linarith
  have hlog : log (2 * m) ≤ 2 * m := by
    linarith [log_le_sub_one_of_pos (show 0 < 2 * m by positivity)]
  have hmesh' : m ≤ (L : ℝ) * b ^ (1 / 6 : ℝ) := hmesh.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hBp.le hBb (by norm_num)) (by positivity))
  have hbB : b / B ≤ D := by
    have hmB : m ≤ (L : ℝ) * B := hmesh.trans (mul_le_mul_of_nonneg_left
      (by simpa using rpow_le_rpow_of_exponent_le hB (show (1 / 6 : ℝ) ≤ 1 by norm_num))
      (by positivity))
    apply (div_le_iff₀ hBp).2
    dsimp [D]
    nlinarith only [hgap, mul_le_mul_of_nonneg_left hlog hC.le,
      mul_le_mul_of_nonneg_left hmB (show 0 ≤ 2 * C by positivity)]
  have hrat1 : 1 ≤ b / B := (one_le_div hBp).2 hBb
  have hrat : (b / B) ^ κ ≤ b / B := by
    simpa using rpow_le_rpow_of_exponent_le hrat1 hκ1
  have hratlo : 1 ≤ (b / B) ^ κ := one_le_rpow hrat1 hκ
  have hA : a = sqrt b * (b / B) ^ κ := amplitude n hn β B b hβ hBp hbp
  have hsqrt : 0 < sqrt b := sqrt_pos.mpr hbp
  have hsq : sqrt b ^ 2 = b := sq_sqrt hbp.le
  have hsix : b ^ (1 / 6 : ℝ) ≤ sqrt b := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have hmroot : m ≤ (L : ℝ) * sqrt b :=
    hmesh'.trans (mul_le_mul_of_nonneg_left hsix (by positivity))
  have hmroot2 : m ^ 2 ≤ (L : ℝ) ^ 2 * sqrt b := by
    calc
      _ ≤ ((L : ℝ) * b ^ (1 / 6 : ℝ)) ^ 2 := pow_le_pow_left₀ hmp.le hmesh' _
      _ = (L : ℝ) ^ 2 * b ^ (1 / 3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (b ^ (1 / 6 : ℝ)) 2, ← rpow_mul hbp.le]
        norm_num
      _ ≤ _ := by
        rw [sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le hb1 (by norm_num)) (sq_nonneg _)
  have h1 : sqrt b / b ≤ L / m := by
    rw [div_le_div_iff₀ hbp hmp]
    nlinarith only [mul_le_mul_of_nonneg_left hmroot hsqrt.le, hsq]
  have h2 : a / b ≤ D * L / m := by
    rw [hA, mul_comm, mul_div_assoc]
    exact (mul_le_mul (hrat.trans hbB) h1 (by positivity) (by linarith)).trans_eq
      (by ring)
  have hdiff : |a - sqrt b| ≤ 2 * C * D * (L : ℝ) ^ 2 / m := by
    rw [hA, ← mul_sub_one, abs_of_nonneg (by positivity : 0 ≤ sqrt b * ((b / B) ^ κ - 1))]
    have hreg : sqrt b * (b / B - 1) = (b / B) * ((b - B) / sqrt b) := by
      field_simp
      nlinarith
    calc
      _ ≤ sqrt b * (b / B - 1) := by gcongr
      _ = _ := hreg
      _ ≤ D * (C * (2 * m) / sqrt b) := by
        apply mul_le_mul hbB _ (by positivity [sub_nonneg.mpr hBb]) (by linarith)
        exact div_le_div_of_nonneg_right
          (hgap.trans (mul_le_mul_of_nonneg_left hlog hC.le)) hsqrt.le
      _ ≤ _ := by
        rw [le_div_iff₀ hmp]
        rw [show D * (C * (2 * m) / sqrt b) * m =
          (2 * C * D * m ^ 2) / sqrt b by ring, div_le_iff₀ hsqrt]
        have h := mul_le_mul_of_nonneg_left hmroot2
          (show 0 ≤ 2 * C * D by positivity)
        convert h using 1
        ring
  refine ⟨by rw [hA]; positivity, ?_, ?_, ?_⟩
  · exact h2.trans (div_le_div_of_nonneg_right
      (by dsimp [K]; linarith [show 0 ≤ 2 * C * D * (L : ℝ)^2 by positivity]) hmp.le)
  · exact h1.trans (div_le_div_of_nonneg_right
      (by dsimp [K]; linarith [show 0 ≤ D * (L : ℝ) by positivity,
        show 0 ≤ 2 * C * D * (L : ℝ)^2 by positivity]) hmp.le)
  · exact hdiff.trans (div_le_div_of_nonneg_right
      (by dsimp [K]; linarith [show 0 ≤ D * (L : ℝ) by positivity]) hmp.le)

end SigmaModel.FieldValueProof
