module

public import KPZ.Statements.Window
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theorem 3.1 of the SHF paper, Case 2: the window arithmetic

Case 2 of the proof of Theorem 3.1 (`paper-shf/sections/03-junction.tex`, Section 3.3): if
`ε ≥ c₀ √a`, then `v a / ε² ≤ C / (1 + log(1/a))`:
"If `ε² ≥ √a`, then `va/ε² ≤ V'√a`. Otherwise `c₀√a ≤ ε < a^{1/4}`, so that
`log(1/ε) > ¼ log(1/a)`, and (e.window.one) gives `1/v > (8π)⁻¹ log(1/a) - V'`. If
`log(1/a) ≥ 16πV'`, this is at least `(16π)⁻¹ log(1/a)`, and `va/ε² ≤ 16π c₀^{-2}/log(1/a)`. If
`log(1/a) < 16πV'`, then `va/ε² ≤ V' c₀^{-2}`, and `1 + log(1/a)` is bounded."
-/

namespace KPZ.SHF

/-- The constant of Case 2. -/
@[expose] public noncomputable def junctionCaseTwoConst (V' c₀ : ℝ) : ℝ :=
  3 * V' + (32 * Real.pi + V' * (1 + 16 * Real.pi * V')) / c₀ ^ 2

/-- **Case 2 of the proof of Theorem 3.1**: `(a v / ε²)(1 + log(1/a)) ≤ C`. -/
public theorem junction_case_two {V' c₀ d v a : ℝ} (hV : 1 ≤ V') (hc₀ : 0 < c₀)
    (hw : Window V' d v) (ha : 0 < a) (ha1 : a ≤ 1) (hda : c₀ * Real.sqrt a ≤ d) :
    a * v / d ^ 2 * (1 + Real.log (1 / a)) ≤ junctionCaseTwoConst V' c₀ := by
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hπ := Real.pi_pos
  set L := Real.log (1 / a) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by rw [one_div]; exact one_le_inv_iff₀.2 ⟨ha, ha1⟩)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hd2 : c₀ ^ 2 * a ≤ d ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hda 2
    rwa [mul_pow, hsa2] at this
  have had : a / d ^ 2 ≤ 1 / c₀ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hav : a * v / d ^ 2 ≤ V' / c₀ ^ 2 := by
    calc a * v / d ^ 2 = a / d ^ 2 * v := by ring
      _ ≤ 1 / c₀ ^ 2 * V' := mul_le_mul had hw.v_le hv.le (by positivity)
      _ = V' / c₀ ^ 2 := by ring
  have hC : 0 ≤ (32 * Real.pi + V' * (1 + 16 * Real.pi * V')) / c₀ ^ 2 := by
    have : 0 ≤ V' := zero_le_one.trans hV
    positivity
  unfold junctionCaseTwoConst
  by_cases hA : Real.sqrt a ≤ d ^ 2
  · -- `a v / ε² ≤ V' √a` and `√a (1 + log(1/a)) ≤ 3`
    have h1 : a * v / d ^ 2 ≤ V' * Real.sqrt a := by
      rw [div_le_iff₀ (by positivity)]
      calc a * v ≤ a * V' := mul_le_mul_of_nonneg_left hw.v_le ha.le
        _ = V' * Real.sqrt a * Real.sqrt a := by rw [mul_assoc, ← sq, hsa2]; ring
        _ ≤ V' * Real.sqrt a * d ^ 2 :=
            mul_le_mul_of_nonneg_left hA (mul_nonneg (zero_le_one.trans hV) hsa.le)
    have hlog : L ≤ 2 / Real.sqrt a := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 hsa)
      have e : L = 2 * Real.log (Real.sqrt a)⁻¹ := by
        rw [hLdef, Real.log_inv, Real.log_sqrt ha.le, one_div, Real.log_inv]; ring
      rw [e, div_eq_mul_inv]
      linarith
    have h2 : Real.sqrt a * (1 + L) ≤ 3 := by
      have hs1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1
      have : Real.sqrt a * L ≤ 2 := by
        calc Real.sqrt a * L ≤ Real.sqrt a * (2 / Real.sqrt a) :=
              mul_le_mul_of_nonneg_left hlog hsa.le
          _ = 2 := by field_simp
      nlinarith
    calc a * v / d ^ 2 * (1 + L) ≤ V' * Real.sqrt a * (1 + L) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = V' * (Real.sqrt a * (1 + L)) := by ring
      _ ≤ V' * 3 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hV)
      _ ≤ _ := by linarith
  · push Not at hA
    -- `log(1/ε) > L/4`
    have hlogd : L / 4 < Real.log (1 / d) := by
      have h := Real.log_lt_log (by positivity) hA
      rw [Real.log_pow, Real.log_sqrt ha.le] at h
      rw [hLdef, one_div, Real.log_inv, one_div, Real.log_inv]
      push_cast at h
      linarith
    have hwin := hw.log_le
    by_cases hB : 16 * Real.pi * V' ≤ L
    · have hLpos : 0 < L := lt_of_lt_of_le (by have := zero_lt_one.trans_le hV; positivity) hB
      have hinv : L / (16 * Real.pi) ≤ 1 / v := by
        have e : (2 * Real.pi)⁻¹ * (L / 4) = L / (8 * Real.pi) := by field_simp; ring
        have h3 : (2 * Real.pi)⁻¹ * (L / 4) ≤ (2 * Real.pi)⁻¹ * Real.log (1 / d) :=
          mul_le_mul_of_nonneg_left hlogd.le (by positivity)
        have h4 : V' ≤ L / (16 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
        have h5 : L / (8 * Real.pi) - V' ≥ L / (16 * Real.pi) := by
          have : L / (8 * Real.pi) = 2 * (L / (16 * Real.pi)) := by field_simp; ring
          linarith
        linarith
      have hvL : v ≤ 16 * Real.pi / L := by
        rw [le_div_iff₀ hLpos]
        have := (div_le_div_iff₀ (by positivity) hv).1 hinv
        nlinarith
      have hLL : 1 + L ≤ 2 * L := by
        have : (1 : ℝ) ≤ 16 * Real.pi * V' := by nlinarith [Real.pi_gt_three, Real.pi_pos]
        linarith
      calc a * v / d ^ 2 * (1 + L) = a / d ^ 2 * (v * (1 + L)) := by ring
        _ ≤ 1 / c₀ ^ 2 * (16 * Real.pi / L * (2 * L)) := by
            apply mul_le_mul had _ (by positivity) (by positivity)
            exact mul_le_mul hvL hLL (by positivity) (by positivity)
        _ = 32 * Real.pi / c₀ ^ 2 := by field_simp; ring
        _ ≤ (32 * Real.pi + V' * (1 + 16 * Real.pi * V')) / c₀ ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have : 0 ≤ V' * (1 + 16 * Real.pi * V') := by
              have : 0 ≤ V' := zero_le_one.trans hV
              positivity
            linarith
        _ ≤ _ := le_add_of_nonneg_left (by linarith)
    · push Not at hB
      calc a * v / d ^ 2 * (1 + L) ≤ V' / c₀ ^ 2 * (1 + 16 * Real.pi * V') :=
            mul_le_mul hav (by linarith) (by positivity) (by positivity)
        _ = V' * (1 + 16 * Real.pi * V') / c₀ ^ 2 := by ring
        _ ≤ (32 * Real.pi + V' * (1 + 16 * Real.pi * V')) / c₀ ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (by linarith)

end KPZ.SHF
