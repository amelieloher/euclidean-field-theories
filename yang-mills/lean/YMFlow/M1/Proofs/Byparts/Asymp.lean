module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import YMFlow.Lib.Laplace.Laplace01

/-!
# Byparts, helper: the choice of `A₀`

For `α ≥ A₀` (`ℓ = log α`, `s = α^{-1/2}`): `ℓ ≥ 3`, `sℓ^{2D+7}` small, `R_Y` large against `ℓ⁵`, the
error factors `e^{-cℓ⁵}`, `e^{ℓ^D - ℓ^{D+1}}` and `α^{C'} e^{-c'R/(1+ℓ²)}` at most `s`, and a function of
slower than polynomial growth at most `α^{ε₁}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open Filter Topology

/-- The lower bound of `R' = (R_Y - 1)b - R_f`. -/
def Rlow (ℓ : ℝ) : ℝ := (ℓ ^ 6 - 1) / 2 - 1 - (2 * ℓ ^ 5 + 1)

theorem rpow_half_eq {β : ℝ} (hβ : 0 < β) (x : ℝ) : β ^ x = Real.exp (Real.log β * x) :=
  Real.rpow_def_of_pos hβ x

/-- `2ℓ^{2D+7} < s⁻¹`, `3sℓ^{2D+7} < r₀`, `s ≤ c₂/(3ℓ^{2D+7})` eventually. -/
theorem ev_scale (k : ℝ) {r₀ c₂ : ℝ} (hr₀ : 0 < r₀) (hc₂ : 0 < c₂) : ∀ᶠ β : ℝ in atTop,
    2 * Real.log β ^ k < (β ^ (-(1 / 2 : ℝ)))⁻¹ ∧
    3 * (β ^ (-(1 / 2 : ℝ)) * Real.log β ^ k) < r₀ ∧
    β ^ (-(1 / 2 : ℝ)) ≤ c₂ / (3 * Real.log β ^ k) := by
  filter_upwards [Lib.Laplace.ev_s_log k, Lib.Laplace.ev_small (by norm_num : (0 : ℝ) < 1 / 2), Lib.Laplace.ev_small (by positivity :
    0 < r₀ / 3), Lib.Laplace.ev_small (by positivity : 0 < c₂ / 3), eventually_gt_atTop 0]
    with β ⟨h1, hk⟩ h2 h3 h4 hb
  have hs : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hb _
  refine ⟨?_, by linarith, ?_⟩
  · rw [← one_div, lt_div_iff₀ hs]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

theorem ev_R (R₀ : ℝ) (hR₀ : 0 ≤ R₀) : ∀ᶠ β : ℝ in atTop,
    4 * R₀ + 4 * Real.log β ^ 5 + 5 ≤ Real.log β ^ 6 := by
  filter_upwards [Lib.Laplace.ev_log_ge (4 * R₀ + 10)] with β h
  set ℓ := Real.log β
  have h1 : 1 ≤ ℓ := by linarith
  have h5 : 1 ≤ ℓ ^ 5 := one_le_pow₀ h1
  have : ℓ ^ 6 = ℓ * ℓ ^ 5 := by ring
  nlinarith

theorem ev_Rlow {C' c' : ℝ} (hc' : 0 < c') : ∀ᶠ β : ℝ in atTop,
    β ^ |C'| * Real.exp (-(c' * Rlow (Real.log β)) / (1 + Real.log β ^ 2)) ≤
      β ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [Lib.Laplace.ev_log_ge 20, Lib.Laplace.ev_log_ge (8 * (|C'| + 1) / c'), eventually_gt_atTop 0]
    with β h1 h2 hb
  set ℓ := Real.log β with hℓ
  rw [rpow_half_eq hb, rpow_half_eq hb, ← Real.exp_add, Real.exp_le_exp]
  have hl : 1 ≤ ℓ := by linarith
  have h3 : 8 * (|C'| + 1) ≤ c' * ℓ := by rw [div_le_iff₀ hc'] at h2; linarith
  have hR : ℓ ^ 6 / 4 ≤ Rlow ℓ := by
    unfold Rlow
    have : 20 * ℓ ^ 5 ≤ ℓ ^ 6 := by
      have : ℓ ^ 6 = ℓ * ℓ ^ 5 := by ring
      nlinarith [one_le_pow₀ (n := 5) hl]
    nlinarith [one_le_pow₀ (n := 5) hl]
  have hq : 0 < 1 + ℓ ^ 2 := by positivity
  have h4 : ℓ * (|C'| + 1 / 2) * (1 + ℓ ^ 2) ≤ c' * Rlow ℓ := by
    have h8 : 0 ≤ |C'| := abs_nonneg _
    have a2 : 1 + ℓ ^ 2 ≤ 2 * ℓ ^ 2 := by nlinarith
    have b1 : 8 * (|C'| + 1) * ℓ ^ 5 ≤ c' * ℓ * ℓ ^ 5 :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have b2 : ℓ ^ 3 ≤ ℓ ^ 5 := pow_le_pow_right₀ hl (by norm_num)
    calc ℓ * (|C'| + 1 / 2) * (1 + ℓ ^ 2) ≤ ℓ * (|C'| + 1) * (2 * ℓ ^ 2) := by
          gcongr; linarith
      _ = 2 * (|C'| + 1) * ℓ ^ 3 := by ring
      _ ≤ 2 * (|C'| + 1) * ℓ ^ 5 := by gcongr
      _ ≤ c' * (ℓ ^ 6 / 4) := by nlinarith
      _ ≤ c' * Rlow ℓ := mul_le_mul_of_nonneg_left hR hc'.le
  have h9 : ℓ * (|C'| + 1 / 2) ≤ c' * Rlow ℓ / (1 + ℓ ^ 2) := by
    rw [le_div_iff₀ hq]; exact h4
  rw [neg_div]
  linarith

theorem ev_tail {cF : ℝ} (hcF : 0 < cF) : ∀ᶠ β : ℝ in atTop,
    Real.exp (-(cF / 2 * Real.log β ^ 5)) ≤ β ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [Lib.Laplace.ev_log_ge 1, Lib.Laplace.ev_log_ge cF⁻¹, eventually_gt_atTop 0] with β h1 h2 hb
  set ℓ := Real.log β with hℓ
  rw [rpow_half_eq hb, Real.exp_le_exp]
  have h3 : 1 ≤ cF * ℓ := by rwa [inv_le_iff_one_le_mul₀' hcF] at h2
  have h4 : ℓ ≤ ℓ ^ 4 := le_self_pow₀ h1 (by norm_num)
  have h5 : ℓ ^ 4 ≤ (cF * ℓ) * ℓ ^ 4 := le_mul_of_one_le_left (by positivity) h3
  have : cF * ℓ ^ 5 = (cF * ℓ) * ℓ ^ 4 := by ring
  nlinarith

theorem ev_jensen {D : ℝ} (hD : 1 ≤ D) : ∀ᶠ β : ℝ in atTop,
    Real.exp (Real.log β ^ D - Real.log β ^ (D + 1)) ≤ β ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [Lib.Laplace.ev_log_ge 2, eventually_gt_atTop 0] with β h1 hb
  set ℓ := Real.log β with hℓ
  rw [rpow_half_eq hb, Real.exp_le_exp]
  have hl : 0 < ℓ := by linarith
  have h2 : ℓ ^ (D + 1) = ℓ ^ D * ℓ := Real.rpow_add_one hl.ne' D
  have h3 : ℓ ≤ ℓ ^ D := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ ℓ) hD
  nlinarith

end YMFlow.M1.Byparts
