module

public import SigmaModel.Proofs.Mob.Telescope.Recurrence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform scale and margin conditions for the descendant cells of L5337. -/

public section

namespace SigmaModel.MobTelescope

open Filter

theorem small_epsilon (c : ℝ) (hc : 0 < c) :
    ∃ b₀ > (1 : ℝ), ∀ b ≥ b₀, 3 * c * mobEpsilon b < 1 / 2 := by
  have hlim : Tendsto mobEpsilon atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  have hpos : 0 < (1 / 2 : ℝ) / (3 * c) := by positivity
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const hpos)
  refine ⟨max 2 b₀, by linarith [le_max_left (2 : ℝ) b₀], fun b hb => ?_⟩
  have h := hb₀ b ((le_max_right _ _).trans hb)
  have hh := (lt_div_iff₀ (by positivity : 0 < 3 * c)).mp h
  linarith only [show 3 * c * mobEpsilon b = mobEpsilon b * (3 * c) by ring, hh]

theorem remaining_zero {n L : ℕ} {β : ℝ} {B : ℕ → ℝ} (hn : 3 ≤ n)
    (h : IsRemaining n β ((L : ℝ) ^ 0) (B 0)) : B 0 = β := by
  apply isRemaining_unique hn h
  simp only [pow_zero, IsRemaining, le_refl, Real.log_one, sub_zero, true_and]
  exact ⟨h.2.1, h.2.1, trivial⟩

theorem window_down {n L N j t w : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β Pper : ℝ} {B : ℕ → ℝ}
    (hrem : ∀ i ≤ j, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hB : 1 ≤ B j) (hP : 0 ≤ Pper)
    (hlarge : 2 * stiffGamma n L * Pper ≤ B j * Real.log L)
    (hw : MobRectWindow L N j t w (B j) Pper) (i : ℕ) (hi : i ≤ j) :
    MobRectWindow L N i t w (B i) Pper := by
  have hp : L ^ i ≤ L ^ j := Nat.pow_le_pow_right (by omega) hi
  exact ⟨hi.trans hw.1, hw.2.1, hw.2.2.1,
    (Nat.mul_le_mul_left 2 hp).trans hw.2.2.2.1, hp.trans hw.2.2.2.2.1,
    SpinPredictionBounds.margin_down hn hL (hrem i hi) (hrem j le_rfl)
      hi hB hP hlarge hw.2.2.2.2.2⟩

theorem inv_pow_rpow {b : ℝ} (hb : 0 < b) (R : ℕ) :
    b ^ (-(R : ℝ)) = b⁻¹ ^ R := by
  rw [Real.rpow_neg hb.le, Real.rpow_natCast, inv_pow]

end SigmaModel.MobTelescope
