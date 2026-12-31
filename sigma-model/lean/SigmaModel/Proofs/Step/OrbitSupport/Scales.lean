module

public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale thresholds for MovedOrbitSupport, L1804 and L1820–L1823. -/

public section

namespace SigmaModel.OrbitSupport

open Filter
open scoped Topology

/-- The logarithmic cutoff divided by the square root of the strength tends to zero. -/
theorem tendsto_log_pow_div_sqrt (P : ℝ) :
    Tendsto (fun b : ℝ => Real.log b ^ P / Real.sqrt b) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero P (1 / 2)
    (by norm_num)).comp Real.tendsto_log_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  change Real.log b ^ P * Real.exp (-(1 / 2 : ℝ) * Real.log b) = _
  have he : Real.exp (-(1 / 2 : ℝ) * Real.log b) = (Real.sqrt b)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb, ← Real.exp_neg]
    congr 1
    ring
  rw [he, ← div_eq_mul_inv]

/-- The small-angle bound and the two window bounds hold simultaneously at large height. -/
theorem orbit_scale_threshold {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L)
    (P Kc : ℝ) (hKc : 1 ≤ Kc) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ k : ℕ, 1 ≤ k →
      (14 : ℝ) ≤ stepM n L H k ∧ (14 : ℝ) ≤ stepM n L H (k - 1) ∧
      stepM n L H k ≤ 4 * stepM n L H (k - 1) ∧
      0 < stepU n L H P k ∧ 3 * Kc * stepU n L H P k ≤ 1 / 8 := by
  have hγ := ExpReferenceWindows.gamma_nonneg hn hL
  have hK : 0 < 24 * Kc := by linarith
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_log_pow_div_sqrt P).eventually (Iio_mem_nhds (inv_pos.mpr hK)))
  refine ⟨max B (max (Real.exp 4) (stiffGamma n L + 2)), fun H hH k hk => ?_⟩
  have hHt (j : ℕ) : H ≤ stepH n L H j := by
    unfold stepH
    exact le_add_of_nonneg_right (mul_nonneg hγ (Nat.cast_nonneg _))
  have hexp (j : ℕ) : Real.exp 4 ≤ stepH n L H j :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hH.trans (hHt j)))
  have hpos (j : ℕ) : 0 < stepH n L H j := (Real.exp_pos 4).trans_le (hexp j)
  have hlog (j : ℕ) : 4 ≤ Real.log (stepH n L H j) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (hexp j)
  have hbound : max (Real.exp 1) (stiffGamma n L + 2) ≤ H := by
    apply max_le
    · exact (Real.exp_le_exp.mpr (by norm_num)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans hH))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hm := ExpReferenceWindows.window_scale_bounds hγ hk hbound
    (M := stepM n L H k) (M' := stepM n L H (k - 1)) rfl rfl
  have hwindow (j : ℕ) : (14 : ℝ) ≤ stepM n L H j := by
    have hc := Nat.le_ceil (Real.log (stepH n L H j) ^ 2)
    change _ ≤ (stepM n L H j : ℝ) at hc
    nlinarith [hlog j]
  refine ⟨hwindow k, hwindow (k - 1), hm.2, ?_, ?_⟩
  · unfold stepU stepP
    exact div_pos (Real.rpow_pos_of_pos (by linarith [hlog k]) _) (Real.sqrt_pos.2 (hpos k))
  · have hb := hB _ ((le_max_left _ _).trans (hH.trans (hHt k)))
    change Real.log (stepH n L H k) ^ P / √(stepH n L H k) < _ at hb
    rw [← one_div] at hb
    have ht := (lt_div_iff₀ hK).mp hb
    unfold stepU stepP
    nlinarith

end SigmaModel.OrbitSupport
