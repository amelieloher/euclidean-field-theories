module

public import SigmaModel.Statements.Join.Cutoff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! JoinTimeWeight, L1 (P2:L4167–4169 replaced). -/

public section

namespace SigmaModel

theorem JoinTimeWeight.proof : JoinTimeWeight.Stmt := by
  intro χ T hT
  by_cases h : χ = 0
  · subst h
    refine ⟨by simp [joinTimeWeight, hT], by simp [joinTimeWeight], by simp,
      by simp [joinTimeWeight], ?_⟩
    have : joinTimeWeight 0 = fun T => T := by funext t; simp [joinTimeWeight]
    rw [this]
    simp
  · have h2 : 0 < χ ^ 2 := by positivity
    have e : joinTimeWeight χ = fun T => (1 - Real.exp (-χ ^ 2 * T)) / χ ^ 2 := by
      funext t
      simp [joinTimeWeight, h]
    have h3 : Real.exp (-χ ^ 2 * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h4 := Real.add_one_le_exp (-χ ^ 2 * T)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e]; exact div_nonneg (by linarith) h2.le
    · rw [e]; dsimp only; rw [div_le_iff₀ h2]; nlinarith
    · intro _
      rw [e]
      dsimp only
      rw [div_eq_mul_inv]
      have := (Real.exp_pos (-χ ^ 2 * T)).le
      have hi : 0 < (χ ^ 2)⁻¹ := by positivity
      nlinarith
    · simp [e]
    · have hd : HasDerivAt (fun T : ℝ => (1 - Real.exp (-χ ^ 2 * T)) / χ ^ 2)
          (Real.exp (-χ ^ 2 * T)) T := by
        have h1 : HasDerivAt (fun T : ℝ => -χ ^ 2 * T) (-χ ^ 2) T := by
          simpa using (hasDerivAt_id T).const_mul (-χ ^ 2)
        have := (h1.exp.const_sub 1).div_const (χ ^ 2)
        convert this using 1
        field_simp
      rw [e, hd.deriv]
      field_simp
      ring

end SigmaModel
