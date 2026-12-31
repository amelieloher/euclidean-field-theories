module

public import SigmaModel.Proofs.Mob.WeakPeriod.Lower
public import SigmaModel.Statements.Drift.Setup
public import SigmaModel.Statements.Loc.Prefix
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Full weak-period geometry and thresholds for MobCostWeakPeriod
L5149–L5150 and L5297–L5303. The margin and all earlier remaining strengths
give the domain of the smooth recursion.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobWeakPeriod

theorem weakPeriodSides {n L m R j : ℕ} [NeZero R]
    {β H : ℝ} (hm : 2 ≤ m)
    (hj : j ≤ gridTop n L H β) (hR : IsFullWeakPeriod n L m H β R) :
    L ^ j ∣ R ∧ 2 * L ^ j ≤ R := by
  have hdiv := (Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow L hj)).trans hR.2.2
  refine ⟨(Nat.dvd_mul_left _ _).trans hdiv, ?_⟩
  exact (Nat.mul_le_mul_right _ hm).trans (Nat.le_of_dvd (NeZero.pos R) hdiv)

theorem weakWindow {n L m R j : ℕ} [NeZero R]
    {β H B Pper : ℝ} (hm : 2 ≤ m)
    (hj : j ≤ gridTop n L H β) (hR : IsFullWeakPeriod n L m H β R)
    (hmargin : LocMarginAt L (gridTop n L H β) j (gridTop n L H β) R R B Pper) :
    MobRectWindow L (gridTop n L H β) j R R B Pper := by
  have h := weakPeriodSides hm hj hR
  exact ⟨hj, hR.1, hR.1, h.2, by omega, _, hmargin⟩

theorem earlierRemaining {n L k j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) (hk : k ≤ j)
    {β B B' : ℝ} (hB : IsRemaining n β ((L : ℝ) ^ k) B)
    (hB' : IsRemaining n β ((L : ℝ) ^ j) B') : B' ≤ B := by
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hk' : (k : ℝ) ≤ j := by exact_mod_cast hk
  apply ((logLength_strictMonoOn hn).le_iff_le hB'.2.2.1 hB.2.2.1).mp
  rw [hB.2.2.2, hB'.2.2.2, Real.log_pow, Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_right hk' (Real.log_nonneg hL')]

theorem smoothThreshold (c : ℝ) (hc : 0 < c) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ B ≥ B₀, 3 * c * mobEpsilon B < 1 / 2 := by
  have h : Tendsto (fun x : ℝ => x ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  have h' := h.eventually_lt_const (show (0 : ℝ) < 1 / (6 * c) by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp h'
  refine ⟨max 2 T, lt_of_lt_of_le one_lt_two (le_max_left _ _), fun B hB => ?_⟩
  have hB' := hT B ((le_max_right _ _).trans hB)
  change mobEpsilon B < 1 / (6 * c) at hB'
  have hmul := (lt_div_iff₀ (show 0 < 6 * c by positivity)).mp hB'
  nlinarith only [hmul]

theorem invSqrt_le_epsilon {B : ℝ} (hB : 1 ≤ B) : 1 / Real.sqrt B ≤ mobEpsilon B := by
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith : 0 ≤ B)]
  exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)

end SigmaModel.MobWeakPeriod
