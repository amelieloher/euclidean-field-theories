module

public import Phi44Eps.Defs.P1a.Critical

/-! # The late coupling for every `C₀ ≥ 2` (paper `paper/phi44eps.tex`, lines 2620–2630 and 3425) -/

@[expose] public section

open scoped ENNReal

namespace Phi44Eps

/-- Intermediate statement of the proof of Theorem A. "The proof of Theorem `t.critical` in Section 8 allows every `C₀ ≥ 2` in (e.Rg)" (line 3425; line 2627: "This proves the second formula for
every choice of `C₀ ≥ 2`"). So (e.thm.Alate) holds from the length `R_g'`, the length (e.Rg) with `C₀ = 2`, on. Lemma `l.fix.late` (line 3657) needs it at `R ≥ ε⁻² R_g'`, which is shorter than the
length `R_g` of Theorem A. By `lateLengthWith_mono` it contains (e.thm.Alate) for every `C₀ ≥ 2`. The thresholds are quantified as in Theorem A. -/
def LateRunningCoupling.Stmt : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Rstar : ℝ, R₀ ≤ Rstar →
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    ∀ R : ℝ, lateLengthWith 2 Rstar ε g ≤ R →
      |runningBeta ε g (criticalMass ε g) R - 9 / (2 * Real.pi ^ 2)| ≤ C * ε ∧
      |runningCoupling ε g (criticalMass ε g) R - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2

/-- The length (e.Rg) does not decrease in `C₀`. -/
theorem lateLengthWith_mono {C C' Rstar ε : ℝ} (g : ℝ≥0∞) (hC : C ≤ C') (hR : 0 ≤ Rstar) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    lateLengthWith C Rstar ε g ≤ lateLengthWith C' Rstar ε g := by
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have h3 : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
  unfold lateLengthWith
  gcongr

/-- `R_* ≤ R_g` for `0 < ε ≤ 1`, so the bounds (e.thm.A) hold at late lengths. -/
theorem le_lateLength {Rstar ε : ℝ} (g : ℝ≥0∞) (hR : 0 ≤ Rstar) (h0 : 0 < ε) (h1 : ε ≤ 1) : Rstar ≤ lateLength Rstar ε g := by
  have h := lateLengthWith_mono g (show (0 : ℝ) ≤ 3 by norm_num) hR h0 h1
  simpa [lateLengthWith, lateLength] using h

end Phi44Eps
