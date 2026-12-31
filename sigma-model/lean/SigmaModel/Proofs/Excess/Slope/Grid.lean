module

public import SigmaModel.Defs.Scales

/-! Grid-length comparison for CountSlope and CountInitialWidth (L264–L269, L7241).
-/

public section

open Filter
open scoped Topology

namespace SigmaModel

theorem tendsto_logLength {n : ℕ} (hn : 3 ≤ n) : Tendsto (logLength n) atTop atTop := by
  have hd : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hd)
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hnum : β ≤ 2 * Real.pi * β - Real.log β := by
    have hh := mul_le_mul_of_nonneg_right hpi hβ.le
    linarith [Real.log_le_sub_one_of_pos hβ]
  exact div_le_div_of_nonneg_right hnum hd.le

/-- The last grid length is comparable with `r_β` (L264-L269). -/
theorem grid_compare {n : ℕ} (hn : 3 ≤ n) {L : ℕ} (hL : 2 ≤ L) (H : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β in atTop,
      c * rBeta n β ≤ (L ^ gridTop n L H β : ℕ) ∧
        ((L ^ gridTop n L H β : ℕ) : ℝ) ≤ C * rBeta n β := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos hL1
  refine ⟨Real.exp (-logLength n H) / L, Real.exp (-logLength n H), by positivity,
    Real.exp_pos _, ?_⟩
  filter_upwards [(tendsto_logLength hn).eventually_ge_atTop (logLength n H)] with β hβ
  let x := logLength n β - logLength n H
  have hx : 0 ≤ x := sub_nonneg.mpr hβ
  have hpow (k : ℕ) : ((L ^ k : ℕ) : ℝ) = Real.exp (k * Real.log L) := by
    rw [Real.exp_nat_mul, Real.exp_log hL0]; push_cast; rfl
  have hfl := Nat.floor_le (div_nonneg hx hlog.le)
  have hfl' := Nat.lt_floor_add_one (x / Real.log L)
  rw [hpow]
  change _ * Real.exp (logLength n β) ≤ _ ∧ _ ≤ _ * Real.exp (logLength n β)
  have h1 : (gridTop n L H β : ℝ) * Real.log L ≤ x := (le_div_iff₀ hlog).1 hfl
  have h2 : x < ((gridTop n L H β : ℝ) + 1) * Real.log L := (div_lt_iff₀ hlog).1 hfl'
  constructor
  · rw [div_mul_eq_mul_div, ← Real.exp_add, div_le_iff₀ hL0]
    nth_rw 2 [← Real.exp_log hL0]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [x] at h2; linarith)
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [x] at h1; linarith)

theorem tendsto_rBeta {n : ℕ} (hn : 3 ≤ n) : Tendsto (rBeta n) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_logLength hn)

theorem tendsto_gridLength {n : ℕ} (hn : 3 ≤ n) {L : ℕ} {H c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hgrid : ∀ᶠ β in atTop, c₁ * rBeta n β ≤ (L ^ gridTop n L H β : ℕ) ∧
      ((L ^ gridTop n L H β : ℕ) : ℝ) ≤ c₂ * rBeta n β) :
    Tendsto (fun β => L ^ gridTop n L H β) atTop atTop := by
  refine tendsto_natCast_atTop_iff (R := ℝ).1 ?_
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rBeta hn).const_mul_atTop hc₁)
  filter_upwards [hgrid] with β hβ using hβ.1

end SigmaModel
