module

public import Phi44Eps.Defs.Core.FreeState

/-!
# Background: the laws of finite ferromagnets are probability measures with all exponential moments

Paper `paper/phi44eps.tex`, lines 744–749. Almost every other proof uses it.

For `g = ⊤` the paper has `b > 0`. For `g = ⊤` and `b ≤ 0` the statement is about the degenerate extension `√b = 0`: the law is the unit mass at the field `0`, and the finite partition function is `2^|X|`. It is true as well. No use in the paper needs it; in Lean `FerroLawDecoupled.Stmt`, which has only `0 < g`, does.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- For `0 < g ≤ ∞` the density in (e.ferro.law, line 744) has a finite positive integral, for every matrix `J` and every field, and the law has all exponential moments. -/
def FerroLawIsProbability.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < g →
    ferroPartition g b J h ≠ 0 ∧ ferroPartition g b J h ≠ ⊤ ∧
    ∀ F : (X → ℝ) → ℝ, Continuous F → ExpBounded F → Integrable F (ferroLaw g b J h)

end Phi44Eps
