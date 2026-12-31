module

public import SigmaModel.Statements.Obs.Scales
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales
import Mathlib.Tactic.Linarith

/-! GridStrength, L264 and L1024: the input height on the observation grid. -/

public section

namespace SigmaModel

theorem GridStrength.proof : GridStrength.Stmt := by
  intro n L hn hL
  let γ := stiffGamma n L
  have hγ : 0 ≤ γ := ExpReferenceWindows.gamma_nonneg hn (by omega)
  refine ⟨max 2 (2 * γ), ?_⟩
  intro H β hH hβ
  have hh : 2 ≤ H := (le_max_left _ _).trans hH
  have hγH := (le_max_right _ _).trans hH
  have hγS : 2 * γ ≤ stepH n L H (gridTop n L H β) := by
    exact hγH.trans (le_add_of_nonneg_right (by positivity))
  have hm : (2 * Real.pi)⁻¹ ≤ H := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hr : IsRemaining n β ((L : ℝ) ^ (0 : ℕ)) β := by
    rw [pow_zero]
    exact isRemaining_one (hm.trans hβ)
  have hu := (LocScore.remainingInRange hn hL hh hβ (Nat.zero_le _) hr
    (by simpa using hγS)).2
  refine ⟨?_, by simpa using hu⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hn0 : 0 < (n : ℝ) - 2 := by linarith
  have hlen : logLength n H ≤ logLength n β :=
    (logLength_strictMonoOn hn).monotoneOn hm (hm.trans hβ) hβ
  have hf := Nat.floor_le (div_nonneg (sub_nonneg.mpr hlen) hlog.le)
  rw [le_div_iff₀ hlog] at hf
  have hf' : (gridTop n L H β : ℝ) * Real.log L ≤ logLength n β - logLength n H := hf
  unfold logLength at hf'
  rw [← sub_div, le_div_iff₀ hn0] at hf'
  have hlog' := Real.log_le_log (show 0 < H by linarith) hβ
  unfold stepH stiffGamma
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  nlinarith

end SigmaModel
