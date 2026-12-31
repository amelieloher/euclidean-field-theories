module

public import SigmaModel.Defs.Scales
public import Mathlib.Probability.Moments.IntegrableExpMul

/-! Stiffness bounds for the weak-scale susceptibility estimate, L7806 and L7850. -/

public section

namespace SigmaModel.PointSusceptibilityTools

open Real

theorem logLength_lower {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 1 ≤ B) :
    B / ((n : ℝ) - 2) ≤ logLength n B := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 2 := by linarith
  unfold logLength
  apply div_le_div_of_nonneg_right _ hden.le
  have hp := mul_le_mul_of_nonneg_right pi_gt_three.le (show 0 ≤ B by linarith)
  linarith [log_le_sub_one_of_pos (show 0 < B by linarith)]

theorem branch_le_one : (2 * π)⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  linarith [pi_gt_three]

/-- The weak-scale length is eventually larger than any fixed length. -/
theorem rBeta_lower {n : ℕ} (hn : 3 ≤ n) {β : ℝ} (hβ : 1 ≤ β) :
    β / ((n : ℝ) - 2) ≤ rBeta n β := by
  unfold rBeta
  linarith [logLength_lower hn hβ, add_one_le_exp (logLength n β)]

/-- The choice of a fixed small fraction of the weak scale enforces a fixed
lower bound on the remaining stiffness throughout the smaller ball. -/
theorem remaining_at_weak_fraction {n : ℕ} (hn : 3 ≤ n) {β H ε u : ℝ}
    (hβ : 1 ≤ β) (hH : 1 ≤ H) (hε : 0 < ε) (hεH : ε ≤ exp (-logLength n H))
    (hu : 1 ≤ u) (huε : u ≤ ε * rBeta n β) :
    ∃ B, IsRemaining n β u B ∧ H ≤ B := by
  have hlog := log_le_log (show 0 < u by linarith) huε
  rw [rBeta, log_mul hε.ne' (exp_pos _).ne', log_exp] at hlog
  have hlogε := log_le_log hε hεH
  rw [log_exp] at hlogε
  have hgap : logLength n H ≤ logLength n β - log u := by linarith
  have hHb : (2 * π)⁻¹ ≤ H := branch_le_one.trans hH
  have hmin := (logLength_strictMonoOn hn).monotoneOn
    (show (2 * π)⁻¹ ∈ Set.Ici (2 * π)⁻¹ from le_rfl) hHb hHb
  obtain ⟨B, hB⟩ := exists_isRemaining hn hu (branch_le_one.trans hβ) (hmin.trans hgap)
  exact ⟨B, hB, (logLength_strictMonoOn hn).le_iff_le hHb hB.2.2.1 |>.mp
    (hgap.trans_eq hB.2.2.2.symm)⟩

/-- A fixed power of remaining stiffness is dominated by one power of the
ratio of the weak scale to the observation length. -/
theorem remaining_power_bound {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {β u B : ℝ}, IsRemaining n β u B → 1 ≤ B →
      B ^ p ≤ K * (rBeta n β / u) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  let t := ((n : ℝ) - 2)⁻¹
  have ht : 0 < t := inv_pos.mpr hd
  refine ⟨(p / t) ^ p, by positivity, ?_⟩
  intro β u B hB hB₁
  have hBp : 0 < B := by linarith
  have hu : 0 < u := by linarith [hB.1]
  have hpow := ProbabilityTheory.rpow_abs_le_mul_exp_abs B hp.le ht.ne'
  rw [abs_of_pos hBp, abs_of_pos ht] at hpow
  have hscale : exp (logLength n B) = rBeta n β / u := by
    rw [hB.2.2.2, exp_sub, exp_log hu, rBeta]
  calc
    B ^ p ≤ (p / t) ^ p * exp (t * B) := hpow
    _ ≤ (p / t) ^ p * exp (logLength n B) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      simpa only [t, div_eq_mul_inv, mul_comm] using logLength_lower hn hB₁
    _ = _ := by rw [hscale]

/-- An explicit threshold for the weak-scale fraction to contain length one. -/
theorem weak_scale_large {n : ℕ} (hn : 3 ≤ n) {β ε : ℝ}
    (hβ : 1 ≤ β) (hε : 0 < ε) (h : ((n : ℝ) - 2) / ε ≤ β) :
    1 ≤ ε * rBeta n β := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hh := (div_le_iff₀ hε).mp h
  calc
    1 ≤ ε * (β / ((n : ℝ) - 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ hd]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (rBeta_lower hn hβ) hε.le

end SigmaModel.PointSusceptibilityTools
