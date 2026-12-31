module

public import SigmaModel.Statements.Bg.Complex.ConvexLine

/-! Asymptotic chord bound (L7132–L7137). -/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.Bg

theorem ConvexLine.proof : ConvexLine.Stmt := by
  intro a s f hf hlim x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hfrac : Tendsto (fun z : ℝ => (f z - f y) / (z - y)) atTop (𝓝 s) := by
    have hinv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hnum := hlim.sub ((tendsto_const_nhds (x := f y)).mul hinv)
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := y)).mul hinv)
    have h := hnum.div hden (by simp)
    simp only [mul_zero, sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 y)] with z hz
    have hz0 : z ≠ 0 := ne_of_gt ((le_max_left _ _).trans_lt hz)
    have hzy : z - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((le_max_right _ _).trans_lt hz))
    change (f z / z - f y * z⁻¹) / (1 - y * z⁻¹) = (f z - f y) / (z - y)
    have hnum_eq : f z / z - f y * z⁻¹ = (f z - f y) / z := by
      rw [sub_div, div_eq_mul_inv (f y)]
    have hden_eq : 1 - y * z⁻¹ = (z - y) / z := by
      rw [sub_div, div_self hz0, div_eq_mul_inv y]
    rw [hnum_eq, hden_eq]
    field_simp [hz0, hzy]
  have hs : (f y - f x) / (y - x) ≤ s := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hfrac ?_
    filter_upwards [eventually_gt_atTop y] with z hz
    exact hf.slope_mono_adjacent hx (hy.trans hz) hxy hz
  have h := (div_le_iff₀ (sub_pos.mpr hxy)).mp hs
  linarith

end SigmaModel.Bg
