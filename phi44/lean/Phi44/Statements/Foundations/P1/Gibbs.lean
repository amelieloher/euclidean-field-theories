module

public import Phi44.Defs.P1.Gibbs

/-!
# Background: finite-volume Gibbs measures, the free state and the largest tempered Gibbs measure

Facts that the definitions of `Phi44.Defs.P1.Gibbs` need in order to mean the paper's objects. They are stated in the
paper's Section 9.1 (lines 2699–2794) with proofs, or taken for granted there. They are background statements, to be proved in
Lean like the others; they are not hypotheses of any statement of Part I (the statements assert what they read).
-/

@[expose] public section

open MeasureTheory

namespace Phi44

/-- The Gibbs measure in a finite set with given exterior spins is a probability measure (line 2703: "the Gibbs measure in `U` has
the density proportional to …"; the partition function is positive and finite because `g > 0`). -/
def SpecificationIsProbability.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam h : ℝ) (U : Finset Site) (η : Field), IsProbabilityMeasure (specification g lam h U η)

/-- The free state exists (line 113: "the limit of the Gibbs measures in boxes with zero exterior spins, which exists by
correlation inequalities"; proof at line 2748): for `g > 0` and every mass, the Gibbs measures in the boxes `[-n,n]⁴` with zero
exterior spins converge weakly, and their limit `freeState g λ` is a probability measure to which they converge locally with all
moments. (Uniqueness of the limit is automatic: `freeState` is the limit of a named sequence.) -/
def FreeStateExists.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ,
    (∃ ν : FiniteMeasure Field, Filter.Tendsto (boxGibbsFinite g lam) Filter.atTop (nhds ν)) ∧
      IsFreeState g lam (freeState g lam)

/-- The free state is a tempered Gibbs measure at zero field (line 2748: "converge … to a tempered Gibbs measure, the free state").
In particular tempered Gibbs measures exist at every mass. -/
def FreeStateIsTemperedGibbs.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ, IsTemperedGibbs g lam 0 (freeState g lam)

/-- At zero field there is exactly one largest tempered Gibbs measure for the stochastic order (Lemma 9.2 `l.extremal`,
line 2756, first sentence; uniqueness because two measures each smaller than the other agree, line 2781). -/
def PlusStateExistsUnique.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ, ∃! γ : Measure Field, IsLargestTemperedGibbs g lam γ

/-- The correlations of the free state are nonnegative (line 2748, Griffiths' inequalities in the form of Ginibre), so the terms
`ENNReal.ofReal E[φ(0)φ(x)]` of `susceptibility` are the paper's. -/
def FreeStateCorrelationsNonnegative.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam : ℝ) (x : Site), 0 ≤ ∫ φ, φ 0 * φ x ∂freeState g lam

/-- The susceptibility does not increase with the mass (line 2748: moments "do not increase with `λ_x`"; used at line 3033). -/
def SusceptibilityAntitone.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → Antitone (susceptibility g)

end Phi44
