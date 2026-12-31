module

public import SigmaModel.Defs.Exp.Regular

/-!
# Scale choices for FreeReferenceWindows and VolumeBookkeeping
The local identification in L1427 uses the long periods of L1306–L1311.
-/

public section

namespace SigmaModel.ExpReferenceWindows

theorem gamma_nonneg {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) :
    0 ≤ stiffGamma n L := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)

theorem height_pos {n L : ℕ} {H : ℝ} {k : ℕ}
    (hγ : 0 ≤ stiffGamma n L) (hH : 1 ≤ H) : 0 < stepH n L H k :=
  zero_lt_one.trans_le (hH.trans (le_add_of_nonneg_right (by positivity)))

theorem window_scale_bounds {n L M M' : ℕ} {H : ℝ} {k : ℕ}
    (hγ : 0 ≤ stiffGamma n L) (hk : 1 ≤ k)
    (hH : max (Real.exp 1) (stiffGamma n L + 2) ≤ H)
    (hM : M = stepM n L H k) (hM' : M' = stepM n L H (k - 1)) :
    1 ≤ M' ∧ M ≤ 4 * M' := by
  let t := stepH n L H (k - 1)
  have htH : H ≤ t := le_add_of_nonneg_right (by positivity)
  have ht₀ : Real.exp 1 ≤ t := (le_max_left _ _).trans (hH.trans htH)
  have ht₂ : stiffGamma n L + 2 ≤ t := (le_max_right _ _).trans (hH.trans htH)
  have hlog : 1 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 1) ht₀
  have ht : 0 < t := (Real.exp_pos 1).trans_le ht₀
  have he : stepH n L H k = t + stiffGamma n L := by
    have he' : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      exact_mod_cast (Nat.sub_add_cancel hk)
    unfold t stepH
    nth_rw 1 [← he']
    ring
  have hle : stepH n L H k ≤ t ^ 2 := by
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ t - 2 by linarith)
      (show 0 ≤ t - 1 by linarith)]
  have hlog' : Real.log (stepH n L H k) ≤ 2 * Real.log t := by
    have h := Real.log_le_log (by rw [he]; positivity) hle
    simpa [Real.log_pow] using h
  have hlog₀ : 0 ≤ Real.log (stepH n L H k) := by
    apply Real.log_nonneg
    rw [he]
    linarith
  have hM'₀ : (Real.log t) ^ 2 ≤ M' := by
    rw [hM']
    exact Nat.le_ceil _
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr fun hz => by
      rw [hz, Nat.cast_zero] at hM'₀
      nlinarith
  · rw [hM]
    apply Nat.ceil_le.mpr
    push_cast
    have hsq : Real.log (stepH n L H k) ^ 2 ≤ (2 * Real.log t) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hlog₀,
        abs_of_nonneg (show 0 ≤ 2 * Real.log t by linarith)])
    linarith [show (2 * Real.log t) ^ 2 = 4 * Real.log t ^ 2 by ring]

end SigmaModel.ExpReferenceWindows
