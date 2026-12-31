module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scales for the observation in Step 3

The initial height, observation time, finest mesh, and early passage estimates from
Step 3 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.LongFlat

/-- The properties of the observation at time `r*T` chosen in Step 3. -/
structure ObservationBounds {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (δ κ H : ℝ)
    (T r i : ℕ) (h : ℝ) : Prop where
  start_pos : 1 ≤ r
  height_ge : max 1 H ≤ h
  log_budget : Real.log ((r * T : ℕ) : ℝ) ≤ κ * h
  before_start : ∀ j : ℕ, 4 ≤ j → j < r → hatGrowthSize η d v P ξ j < h
  early_passage : ∃ j : ℕ, 4 ≤ j ∧ (j : ℝ) ≤ (r : ℝ) * (T : ℝ) ^ (0.01 : ℝ) ∧
    256 * h ≤ hatGrowthSize η d v P ξ j
  growth_cap : hatGrowthSizeMax η d v P ξ (r * T : ℕ) ≤ h * (T : ℝ) ^ δ
  mesh_cap : ((4 : ℝ) ^ i)⁻¹ * (r * T : ℕ) * twoEndedGrowthSize η d v P ξ (r * T : ℕ) ≤
    4 * (T : ℝ) ^ (1 + δ)
  forecast_inputs :
    (r = 1 ∧ i = 0 ∧ twoEndedGrowthSize η d v P ξ (r * T : ℕ) ≤ (T : ℝ) ^ δ) ∨
    (T ≤ r ∧ 4 ≤ r ∧ IsRatioMax η d v P ξ δ r (r * T : ℕ) ∧ h = hatGrowthSize η d v P ξ r ∧
      (4 : ℝ) ^ i ≤ r * h ∧ r * h < (4 : ℝ) ^ (i + 1))

/-- The uniform lower-power case, formulated at integer times. -/
@[expose] def UniformLowerPower (η : Mollifier) (Cw ζ : ℝ) (T₀ : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ T : ℕ, T₀ ≤ T →
    (T : ℝ) ^ ζ ≤ hatGrowthSizeMax η d v P ξ T

/-- Quantitative version of `(log h)^2 = o(log T)` when `h = (log T)^2`,
and of the logarithmic bounds in Step 3 of the proof of Lemma 9.13. -/
theorem eventuallySubpowerScales {κ K H : ℝ} (hκ : 0 < κ) (hK : 0 < K) :
    ∀ᶠ T : ℝ in atTop,
      1 ≤ Real.log T ∧ max 1 H ≤ (Real.log T) ^ 2 ∧
      Real.log T ≤ κ * (Real.log T) ^ 2 ∧
      K * (Real.log (256 * (Real.log T) ^ 2)) ^ 2 ≤ 0.01 * Real.log T := by
  let c := (1000 * (K + 1))⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hKc : K * c ≤ 1 / 1000 := by
    dsimp only [c]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hc₁ : c ≤ 1 := by
    dsimp only [c]
    rw [← one_div, div_le_one (by positivity)]
    linarith
  have hcBound : K * (3 * c) ^ 2 ≤ 0.01 := by
    have hh := mul_le_mul_of_nonneg_left hc₁ (mul_nonneg hK.le hc.le)
    nlinarith only [hh, hKc]
  have hlogSq : ∀ᶠ L : ℝ in atTop, K * (Real.log (256 * L ^ 2)) ^ 2 ≤ 0.01 * L := by
    have hlo := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hc
    have hconst : ∀ᶠ L : ℝ in atTop, Real.log 256 ≤ c * L ^ (1 / 2 : ℝ) :=
      (Tendsto.const_mul_atTop hc (tendsto_rpow_atTop (by norm_num))).eventually_ge_atTop _
    filter_upwards [hlo, hconst, eventually_ge_atTop (1 : ℝ)] with L hL hconst hL₁
    have hL₀ : 0 < L := by linarith
    have hLlog : 0 ≤ Real.log L := Real.log_nonneg hL₁
    have hl : Real.log L ≤ c * Real.sqrt L := by
      simpa only [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg hLlog,
        abs_of_nonneg (Real.rpow_nonneg hL₀.le _)] using hL
    have hlog256 : Real.log 256 ≤ c * Real.sqrt L := by simpa only [Real.sqrt_eq_rpow] using hconst
    have hsum : Real.log (256 * L ^ 2) ≤ (3 * c) * Real.sqrt L := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hL₀.ne'), Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      nlinarith only [hl, hlog256]
    have hnonneg : 0 ≤ Real.log (256 * L ^ 2) := Real.log_nonneg (by nlinarith only [hL₁, sq_nonneg (L - 1)])
    calc
      _ ≤ K * ((3 * c) * Real.sqrt L) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hnonneg hsum 2) hK.le
      _ = (K * (3 * c) ^ 2) * L := by
        rw [mul_pow, Real.sq_sqrt hL₀.le, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcBound hL₀.le
  have hbig : ∀ᶠ T : ℝ in atTop, max 1 (max 1 H + κ⁻¹) ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [Real.tendsto_log_atTop.eventually hlogSq, hbig] with T ht hbigT
  have h₁ : 1 ≤ Real.log T := (le_max_left _ _).trans hbigT
  have hH : max 1 H ≤ Real.log T := (le_add_of_nonneg_right (inv_nonneg.mpr hκ.le)).trans
    ((le_max_right _ _).trans hbigT)
  have hκ' : κ⁻¹ ≤ Real.log T := (le_add_of_nonneg_left
    (zero_le_one.trans (le_max_left 1 H))).trans ((le_max_right _ _).trans hbigT)
  have hκ'' : 1 ≤ κ * Real.log T := by
    simpa only [mul_inv_cancel₀ hκ.ne'] using mul_le_mul_of_nonneg_left hκ' hκ.le
  refine ⟨h₁, hH.trans ?_, ?_, ht⟩
  · nlinarith only [h₁, sq_nonneg (Real.log T - 1)]
  · have hh := mul_le_mul_of_nonneg_right hκ'' (by linarith : 0 ≤ Real.log T)
    nlinarith only [hh]

end KPZ.LongFlat
