module

public import KPZ.Statements.Strong.Units

/-!
# Paper 2: the windows in units of `R_*`

Proof of `KPZ.Strong.StarWindow.Stmt`: `log(1/e^{-2π/v}) = 2π/v`, so the difference in
(e.window) is `0`.
-/

@[expose] public section

namespace KPZ.Strong

theorem starCutoff_pos (v : ℝ) : 0 < starCutoff v :=
  Real.exp_pos _

theorem starCutoff_le_one {v : ℝ} (hv : 0 < v) : starCutoff v ≤ 1 := by
  unfold starCutoff
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- `(2π)⁻¹ log(1/ε) = 1/v` for `ε = e^{-2π/v}`. -/
theorem log_inv_starCutoff {v : ℝ} (hv : 0 < v) :
    (2 * Real.pi)⁻¹ * Real.log (1 / starCutoff v) = 1 / v := by
  unfold starCutoff
  rw [one_div (Real.exp _), ← Real.exp_neg, neg_neg, Real.log_exp]
  field_simp

/-- `ε / R_* = e^{-2π/v}`: the cutoff in units of `R_*`. -/
theorem starCutoff_eq_div {v ε : ℝ} (hε : 0 < ε) : ε / starRadius v ε = starCutoff v := by
  unfold starRadius starCutoff
  rw [Real.exp_neg]
  field_simp

/-- `(e^{-2π/v}, v) ∈ 𝔉_±(C)` for every `C ≥ v` with `C ≥ 0`. -/
theorem starCutoff_twoSidedWindow {C v : ℝ} (hv : 0 < v) (hvC : v ≤ C) :
    TwoSidedWindow C (starCutoff v) v where
  d_pos := starCutoff_pos v
  d_le_one := starCutoff_le_one hv
  v_pos := hv
  v_le := hvC
  abs_sub_le := by
    rw [log_inv_starCutoff hv, sub_self, abs_zero]
    exact hv.le.trans hvC

/-- The windows in units of `R_*` (paper 2, `02-setting.tex:11`). -/
theorem starWindow : StarWindow.Stmt := by
  intro V v hv hvV
  have h := starCutoff_twoSidedWindow (C := max V 1) hv (hvV.trans (le_max_left _ _))
  exact ⟨le_max_right _ _, h, h.toWindow⟩

end KPZ.Strong
