module

public import SigmaModel.Proofs.Excess.Slope.Grid

/-! The floor-scale stiffness comparison used at L6204 and L7314. -/

public section

open Filter

namespace SigmaModel.CountWindow

/-- A fixed fraction of the length unit, rounded down, has uniformly bounded remaining
stiffness on the increasing branch. -/
theorem floor_scale_remaining {n : ℕ} (hn : 3 ≤ n) {d B₀ : ℝ}
    (hd : 0 < d) (hB₀ : (2 * Real.pi)⁻¹ ≤ B₀)
    (hdB : d ≤ Real.exp (-logLength n B₀)) :
    ∃ M : ℝ, B₀ ≤ M ∧ ∀ᶠ β : ℝ in atTop,
      let l := ⌊d * rBeta n β⌋₊
      3 ≤ l ∧ d * rBeta n β / 2 ≤ (l : ℝ) ∧ (l : ℝ) ≤ d * rBeta n β ∧
        ∃ B, IsRemaining n β l B ∧ B₀ ≤ B ∧ B ≤ M := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_logLength hn).eventually_ge_atTop (Real.log 2 - Real.log d))
  let M := max B₀ M₀
  have hBM : B₀ ≤ M := le_max_left _ _
  have hM : Real.log 2 - Real.log d ≤ logLength n M := hM₀ M (le_max_right _ _)
  refine ⟨M, hBM, ?_⟩
  filter_upwards [(tendsto_rBeta hn).eventually_ge_atTop (4 / d),
    eventually_ge_atTop ((2 * Real.pi)⁻¹)] with β hβr hβ
  let l := ⌊d * rBeta n β⌋₊
  have hr : 0 < rBeta n β := Real.exp_pos _
  have hlarge : 4 ≤ d * rBeta n β := by
    simpa only [mul_comm] using (div_le_iff₀ hd).mp hβr
  have hl : 3 ≤ l := Nat.le_floor (by norm_num; linarith)
  have hlpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hhi : (l : ℝ) ≤ d * rBeta n β := Nat.floor_le (by positivity)
  have hlo : d * rBeta n β / 2 ≤ (l : ℝ) := by
    have h := Nat.lt_floor_add_one (d * rBeta n β)
    change _ < (l : ℝ) + 1 at h
    linarith
  refine ⟨hl, hlo, hhi, ?_⟩
  have hlogd : Real.log d ≤ -logLength n B₀ := by
    simpa only [Real.log_exp] using Real.log_le_log hd hdB
  have hloghi := Real.log_le_log hlpos hhi
  rw [Real.log_mul hd.ne' hr.ne', rBeta, Real.log_exp] at hloghi
  have hloglo := Real.log_le_log (show 0 < d * rBeta n β / 2 by positivity) hlo
  rw [Real.log_div (mul_ne_zero hd.ne' hr.ne') (by norm_num),
    Real.log_mul hd.ne' hr.ne', rBeta, Real.log_exp] at hloglo
  have hlow : logLength n B₀ ≤ logLength n β - Real.log l := by linarith
  have hupp : logLength n β - Real.log l ≤ logLength n M := by linarith
  have hmono := logLength_strictMonoOn hn
  have hmin : logLength n (2 * Real.pi)⁻¹ ≤ logLength n B₀ :=
    (hmono.le_iff_le le_rfl hB₀).mpr hB₀
  obtain ⟨B, hB⟩ := exists_isRemaining hn (by exact_mod_cast (show 1 ≤ l by omega))
    hβ (hmin.trans hlow)
  exact ⟨B, hB, (hmono.le_iff_le hB₀ hB.2.2.1).mp (hB.2.2.2 ▸ hlow),
    (hmono.le_iff_le hB.2.2.1 (hB₀.trans hBM)).mp (hB.2.2.2 ▸ hupp)⟩

end SigmaModel.CountWindow
