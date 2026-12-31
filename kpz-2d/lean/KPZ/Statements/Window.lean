module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The windows `𝔉(C₀)` and `𝔉_±(C₀)` of parameters

Sources: Section 8.1 ((8.1)) and Section 9.2 ("A local test").

Section 8.1: "For `C₀ ≥ 1` let `𝔉(C₀)` consist of the pairs `d, v > 0` satisfying
`v ≤ C₀`, `1/v ≥ (2π)⁻¹ log(1/d) - C₀`."

Section 9.2: "the family `𝔉_±(C₀)` given by `0 < d ≤ 1`, `0 < v ≤ C₀` and
`|v⁻¹ - (2π)⁻¹ log(1/d)| ≤ C₀`."

Both are predicates on the cutoff `d` and the strength `v`; the side `l` of the torus is not
part of the window (the statements assume `8 ≤ l` separately, Section 8.1). The
condition `C₀ ≥ 1` of the paper is a hypothesis of the statements, not part of membership.
`𝔉_±(C₀) ⊆ 𝔉(C₀)` is `TwoSidedWindow.toWindow`. The change of units of Section 8.1
is `Window.div_left` (`0 < a ≤ 1`) and `Window.div_left_of_le_two` (`1 < a ≤ 2`).
-/

@[expose] public section

namespace KPZ

/-- The window `𝔉(C₀)` of (8.1): `d, v > 0`, `v ≤ C₀` and
`1/v ≥ (2π)⁻¹ log(1/d) - C₀`.

Section 8.1. The paper takes `C₀ ≥ 1`; statements assume this separately. -/
structure Window (C₀ d v : ℝ) : Prop where
  /-- `d > 0`. -/
  d_pos : 0 < d
  /-- `v > 0`. -/
  v_pos : 0 < v
  /-- `v ≤ C₀`. -/
  v_le : v ≤ C₀
  /-- `1/v ≥ (2π)⁻¹ log(1/d) - C₀`. -/
  log_le : (2 * Real.pi)⁻¹ * Real.log (1 / d) - C₀ ≤ 1 / v

/-- The two-sided window `𝔉_±(C₀)`: `0 < d ≤ 1`, `0 < v ≤ C₀` and
`|1/v - (2π)⁻¹ log(1/d)| ≤ C₀`.

Section 9.2 ("A local test"). It contains the family `𝔖(u⋆)` of Section 9 for `C₀`
large (Section 9.1). -/
structure TwoSidedWindow (C₀ d v : ℝ) : Prop where
  /-- `d > 0`. -/
  d_pos : 0 < d
  /-- `d ≤ 1`. -/
  d_le_one : d ≤ 1
  /-- `v > 0`. -/
  v_pos : 0 < v
  /-- `v ≤ C₀`. -/
  v_le : v ≤ C₀
  /-- `|1/v - (2π)⁻¹ log(1/d)| ≤ C₀`. -/
  abs_sub_le : |1 / v - (2 * Real.pi)⁻¹ * Real.log (1 / d)| ≤ C₀

/-- `𝔉_±(C₀) ⊆ 𝔉(C₀)`. -/
theorem TwoSidedWindow.toWindow {C₀ d v : ℝ} (h : TwoSidedWindow C₀ d v) : Window C₀ d v where
  d_pos := h.d_pos
  v_pos := h.v_pos
  v_le := h.v_le
  log_le := by
    have := (abs_le.mp h.abs_sub_le).1
    linarith

/-- Changing the unit to `aR` with `0 < a ≤ 1` divides `d` by `a` and preserves (8.1).

Section 8.1: "For `0 < a ≤ 1` this preserves (8.1)". -/
theorem Window.div_left {C₀ d v a : ℝ} (h : Window C₀ d v) (ha : 0 < a) (ha1 : a ≤ 1) :
    Window C₀ (d / a) v where
  d_pos := div_pos h.d_pos ha
  v_pos := h.v_pos
  v_le := h.v_le
  log_le := by
    have hd := h.d_pos
    have hlog : Real.log (1 / (d / a)) ≤ Real.log (1 / d) := by
      apply Real.log_le_log (by positivity)
      rw [one_div_div, one_div]
      exact (div_le_iff₀ hd).2 (by nlinarith [inv_mul_cancel₀ hd.ne'])
    have hπ : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    nlinarith [h.log_le, mul_le_mul_of_nonneg_left hlog hπ]

/-- Changing the unit to `aR` with `1 < a ≤ 2` divides `d` by `a`; (8.1) holds with
`C₀ + log 2/(2π)` in place of `C₀`.

Section 8.1: "For `1 < a ≤ 2` it suffices to add `log 2/(2π)` to `C₀`". -/
theorem Window.div_left_of_le_two {C₀ d v a : ℝ} (h : Window C₀ d v) (ha : 1 < a)
    (ha2 : a ≤ 2) :
    Window (C₀ + Real.log 2 / (2 * Real.pi)) (d / a) v where
  d_pos := div_pos h.d_pos (by linarith)
  v_pos := h.v_pos
  v_le := by
    have : 0 ≤ Real.log 2 / (2 * Real.pi) := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      positivity
    linarith [h.v_le]
  log_le := by
    have hd := h.d_pos
    have ha0 : 0 < a := by linarith
    have hlog : Real.log (1 / (d / a)) ≤ Real.log (1 / d) + Real.log 2 := by
      rw [one_div_div, Real.log_div ha0.ne' hd.ne', one_div, Real.log_inv]
      have := Real.log_le_log ha0 ha2
      linarith
    have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hlog hπ.le
    rw [div_eq_mul_inv (Real.log 2)]
    nlinarith [h.log_le]

end KPZ
