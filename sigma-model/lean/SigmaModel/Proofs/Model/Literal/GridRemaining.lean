module

public import SigmaModel.Statements.Model.Literal
import Mathlib.Tactic.Linarith

/-! GridRemaining. The floor bound puts every grid level on the increasing branch (L262–L270). -/

public section

namespace SigmaModel

theorem GridRemaining.proof : GridRemaining.Stmt := by
  intro n hn L hL H β hH hHβ j hj
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos hL1
  have hmono := logLength_strictMonoOn hn
  have hΦ : logLength n H ≤ logLength n β := hmono.monotoneOn hH (hH.trans hHβ) hHβ
  have h1 : (j : ℝ) * Real.log L ≤ logLength n β - logLength n H := by
    have h2 : (j : ℝ) ≤ (logLength n β - logLength n H) / Real.log L :=
      (Nat.le_floor_iff (div_nonneg (sub_nonneg.2 hΦ) hlog.le)).1 hj
    exact (le_div_iff₀ hlog).1 h2
  have h3 : Real.log ((L : ℝ) ^ j) = j * Real.log L := by simp
  have h0 : logLength n (2 * Real.pi)⁻¹ ≤ logLength n H :=
    hmono.monotoneOn (Set.mem_Ici.2 le_rfl) hH hH
  obtain ⟨B, hB⟩ := exists_isRemaining hn (β := β) (r := (L : ℝ) ^ j) (one_le_pow₀ hL1.le)
    (hH.trans hHβ) (by rw [h3]; linarith)
  refine ⟨B, hB, (hmono.le_iff_le hH hB.2.2.1).1 ?_⟩
  rw [hB.2.2.2, h3]
  linarith

end SigmaModel
