module

public import Phi44Eps.Defs.P1a.Critical
public import Phi44Eps.Defs.S7.Constants

/-!
# Block spins: Lemma 8.6

Paper `paper/phi44eps.tex`, lines 2667–2716. `S_R` is `blockSpin ε R`, with the cube `|x|_∞ ≤ R/2`.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Phi44Eps

/-- `-cum(S_R,S_R,S_R,S_R)` under the law `μ`; the number `B₄` of line 2688 if `μ` has the cutoff `r`. -/
noncomputable def blockQuartic (ε R : ℝ) (μ : MeasureTheory.Measure Field) : ℝ := -jointCumulant μ fun _ : Fin 4 => blockSpin ε R

/-- **Lemma 8.6, Removing the cutoff from a block** (`l.crit.removal`, line 2672). Paper: "For the critical field and `r ≥ R ≥ R_*`, `0 ≤ -cum(S_R,S_R,S_R,S_R) + cum_r(S_R,S_R,S_R,S_R) ≤ C g_R R/r`."

Form. `cum` is the cumulant without cutoff. The clause `0 ≤ -cum_R(S_R,…) ≤ C g_R` is added: "`B₄(R) ≤ C g_R` was shown in the last proof" (line 2706), where it is used for Theorem B. `C` is absolute. The moments exist because the free states have exponential
moments (`CriticalObjectsWellDefined`). -/
def BlockCutoffRemoval.Stmt : Prop :=
  ∀ᶠ Cw in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > 0, ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g →
    CriticalObjectsWellDefined ε g ∧
    ∀ R : ℝ, K.Rstar ≤ R →
      (0 ≤ blockQuartic ε R (criticalCutLaw ε g R 0) ∧ blockQuartic ε R (criticalCutLaw ε g R 0) ≤ C * runningCoupling ε g (criticalMass ε g) R) ∧
      ∀ r : ℝ, R ≤ r →
        0 ≤ blockQuartic ε R (criticalLaw ε g) - blockQuartic ε R (criticalCutLaw ε g r 0) ∧
        blockQuartic ε R (criticalLaw ε g) - blockQuartic ε R (criticalCutLaw ε g r 0) ≤ C * runningCoupling ε g (criticalMass ε g) R * (R / r)

end Phi44Eps
