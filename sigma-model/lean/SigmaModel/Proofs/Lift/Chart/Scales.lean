module

public import SigmaModel.Statements.Lift.Chart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Auxiliary torus cardinality and the clipping scale for `LiftChart` (L3875–L3881). -/

public section

open Filter

namespace SigmaModel.LiftChartBounds

theorem aux_card_le (n L : ℕ) [NeZero L] {b : ℝ} (hs : 1 ≤ Real.log b) :
    (Fintype.card (LiftChart.Coord ((liftAux L b).Grp 0) n) : ℝ) ≤
      (4 * (L : ℝ) ^ 2 * n) * Real.log b ^ 80 := by
  let s := Real.log b
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hs40 : 1 ≤ s ^ 40 := one_le_pow₀ hs
  have hceil : (⌈s ^ 40⌉₊ : ℝ) ≤ 2 * s ^ 40 :=
    (Nat.ceil_lt_add_one (pow_nonneg hs0 40)).le.trans (by linarith)
  have hw : (liftAuxSide b : ℝ) ≤ 2 * s ^ 40 := by
    unfold liftAuxSide
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) hceil
  change (Fintype.card (Site (towerSide L (liftAuxSide b) 1 0)
    (towerSide L (liftAuxSide b) 1 0) × Fin n) : ℝ) ≤ _
  simp only [Site, Fintype.card_prod, Fintype.card_fin, ZMod.card, towerSide, Nat.sub_zero,
    pow_one, Nat.cast_mul]
  calc
    _ = (L : ℝ) ^ 2 * ((liftAuxSide b : ℝ) ^ 2 * n) := by ring
    _ ≤ (L : ℝ) ^ 2 * ((2 * s ^ 40) ^ 2 * n) := by
      gcongr
    _ = _ := by simp only [s, mul_pow, ← pow_mul]; ring

theorem eventually_clip_small :
    ∀ᶠ b : ℝ in atTop, 2 * spinNoise b * Real.log b ^ 60 < 1 / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop 60 (show 0 < (1 / 2 : ℝ) by norm_num)).def
    (show 0 < (1 / 8 : ℝ) by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with b hb hb1 hl
  rw [← show ((60 : ℕ) : ℝ) = 60 by norm_num,
    Real.rpow_natCast (Real.log b) 60, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans hl) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 (zero_lt_one.trans_le hb1)
  calc
    _ ≤ (2 * (Real.sqrt b)⁻¹) * (1 / 8 * Real.sqrt b) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 1 / 4 := by field_simp; norm_num
    _ < _ := by norm_num

end SigmaModel.LiftChartBounds
