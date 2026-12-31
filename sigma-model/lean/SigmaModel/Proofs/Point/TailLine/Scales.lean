module

public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Defs.Spin.Amplitude

/-! Fixed-depth choice in the remaining-stiffness grid for PointTailLine, L7836. -/

public section

open Filter

namespace SigmaModel.PointTailLine

/-- A single bounded interval of remaining stiffnesses, at a prescribed cutoff
fraction, can be chosen before the microscopic inverse temperature. -/
theorem depth_choice {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H ε T : ℝ} (hH : 2 ≤ H) (hε : 0 < ε) :
    ∃ h : ℕ, ∃ U β₀ : ℝ, 0 < U ∧ H ≤ β₀ ∧
      ∀ β ≥ β₀, h ≤ gridTop n L H β ∧
        let j := gridTop n L H β - h
        ((L ^ j : ℕ) : ℝ) ≤ ε * rBeta n β / 16 ∧
        ∀ B : ℝ, IsRemaining n β ((L : ℝ) ^ j) B → T ≤ B ∧ B ≤ U := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  obtain ⟨c, C, hc, hC, hg⟩ := grid_compare hn hL H
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (16 * C / ε) hL'
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * T / stiffGamma n L)
  let h := max 2 (max k m)
  have hh : 2 ≤ h := le_max_left _ _
  have hkh : k ≤ h := (le_max_left k m).trans (le_max_right _ _)
  have hmh : (m : ℝ) ≤ h := by exact_mod_cast (le_max_right k m).trans (le_max_right 2 _)
  have hsize : 2 * T ≤ stiffGamma n L * h := by
    have hh' := (div_le_iff₀ hγ).mp (hm.trans hmh)
    linarith
  have hcut : 16 * C / ε ≤ (L : ℝ) ^ h :=
    hk.le.trans (pow_le_pow_right₀ hL'.le hkh)
  have htend := tendsto_gridLength hn hc hg
  have hev : ∀ᶠ β : ℝ in atTop, H ≤ β ∧
      L ^ h ≤ L ^ gridTop n L H β ∧
      ((L ^ gridTop n L H β : ℕ) : ℝ) ≤ C * rBeta n β := by
    filter_upwards [eventually_ge_atTop H, htend.eventually_ge_atTop (L ^ h), hg] with β hβ hp hg'
    exact ⟨hβ, hp, hg'.2⟩
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp hev
  let U := 2 * stepH n L H h
  have hU : 0 < U := by dsimp [U, stepH]; positivity
  refine ⟨h, U, β₀, hU, (hβ₀ β₀ le_rfl).1, ?_⟩
  intro β hβ
  obtain ⟨hHβ, hpow, hgrid⟩ := hβ₀ β hβ
  have hhN := (pow_le_pow_iff_right₀ (by omega : 1 < L)).mp hpow
  let j := gridTop n L H β - h
  have hjN : j ≤ gridTop n L H β := Nat.sub_le ..
  have hdiff : gridTop n L H β - j = h := by dsimp [j]; omega
  refine ⟨hhN, ?_, ?_⟩
  · change ((L ^ j : ℕ) : ℝ) ≤ _
    have he : gridTop n L H β = j + h := by dsimp [j]; omega
    rw [he, Nat.cast_pow, pow_add] at hgrid
    have hhcut := (div_le_iff₀ hε).mp hcut
    have h₁ := mul_le_mul_of_nonneg_left hhcut (show 0 ≤ (L : ℝ) ^ j by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hgrid hε.le
    have hCpos : 0 < C := hC
    rw [Nat.cast_pow]
    nlinarith
  · intro B hB
    have hγh : 2 * stiffGamma n L ≤ stepH n L H h := by
      have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
      dsimp [stepH]
      nlinarith [mul_le_mul_of_nonneg_left hh' hγ.le]
    have hrange := LocScore.remainingInRange hn hL hH hHβ hjN hB (by rwa [hdiff])
    rw [hdiff] at hrange
    have hst : T ≤ stepH n L H h / 2 := by dsimp [stepH]; linarith
    exact ⟨hst.trans hrange.1, hrange.2⟩

/-- The degree exponent is nonnegative, so a bounded top stiffness gives a uniform
amplitude estimate. -/
theorem amplitude_le {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    {β B U : ℝ} (hβ : 0 < β) (hB : 0 < B) (hU : B ≤ U) :
    spinAmplitude n l β B ≤ U ^ spinNu n l * β ^ (-spinNu n l) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hν : 0 ≤ spinNu n l := by
    unfold spinNu harmonicExponent
    exact div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by norm_num)
  unfold spinAmplitude
  calc
    _ ≤ (U / β) ^ spinNu n l :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hU hβ.le) hν
    _ = _ := by rw [Real.div_rpow (hB.le.trans hU) hβ.le, Real.rpow_neg hβ.le, div_eq_mul_inv]

end SigmaModel.PointTailLine
