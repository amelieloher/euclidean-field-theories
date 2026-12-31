module

public import Phi44.Defs.P1.Gibbs

/-!
# Background: the free state, with its domain conditions (successors of two Part I backgrounds)

The backgrounds `Phi44.FreeStateExists.Stmt` and `Phi44.FreeStateCorrelationsNonnegative.Stmt`
(`Phi44/Statements/Foundations/P1/Gibbs.lean`) read literal formulas without asserting the conditions that make them the
paper's objects: the first reads `boxGibbs g λ n` at every `n` without asserting that it is a probability
measure; the second reads a Bochner integral under the literal `limUnder` of `freeState g λ` without asserting that the limit
exists or that the product is integrable. The two statements here
are their successors, to be used instead. Paper lines 113–115, 2703, 2705, 2739–2748.
-/

@[expose] public section

open MeasureTheory

namespace Phi44

/-- Successor of `FreeStateExists.Stmt`, which lacks its domain conditions; use this one.

Paper (line 113): "The *free state* is the limit of the Gibbs measures in boxes with zero exterior spins, which exists by
correlation inequalities"; line 2703: the Gibbs measure in a finite set `U` "has the density proportional to the exponential
of minus the energy"; line 2705: convergence locally with all moments; line 2748: "these Gibbs measures converge locally with
all moments to a tempered Gibbs measure, the free state" (proof at lines 2739–2748).

Form: for `g > 0` and every mass `λ`,
* every box Gibbs measure `boxGibbs g λ n` (box `[-n,n]⁴`, zero exterior spins, zero field) is a probability measure, i.e. its
  normaliser is finite and positive (line 2703). This is the D8 condition for the literal `specification` read at every `n`
  by the next two conjuncts; it is a special case of `SpecificationIsProbability.Stmt`;
* the box Gibbs measures converge weakly to some finite measure (line 113), so that the literal `limUnder` in `freeState g λ`
  is their limit (`freeState_eq_of_tendsto`);
* they converge to `freeState g λ`, a probability measure, locally with all moments (`IsFreeState`, line 2705), which
  includes the integrability of every polynomially bounded continuous function of finitely many spins.

Difference from the original statement: the first conjunct is added. -/
def FreeStateLaw.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ,
    (∀ n : ℕ, IsProbabilityMeasure (boxGibbs g lam n)) ∧
    (∃ ν : FiniteMeasure Field, Filter.Tendsto (boxGibbsFinite g lam) Filter.atTop (nhds ν)) ∧
    IsFreeState g lam (freeState g lam)

/-- Successor of `FreeStateCorrelationsNonnegative.Stmt`, which lacks its domain conditions; use this one.

Paper (line 2748): by the inequalities of Griffiths in the form of Ginibre, in boxes with zero exterior spins and at zero field
the means of monomials are nonnegative; the free state (line 113) is the limit of these Gibbs measures locally with all moments,
so its correlations `E[φ(0)φ(x)]` (the terms of `χ(λ)`, lines 113–115) are nonnegative.

Form: for `g > 0`, every mass `λ`, and every measure `ν` to which the box Gibbs measures, which are probability measures
(line 2703), converge locally with all moments (`IsFreeState g λ ν`, line 2705), `E_ν[φ(0)φ(x)] ≥ 0` for every site `x`
(including `x = 0`). The product `φ(0)φ(x)` is a polynomial of the spins in `{0, x}`, so `IsFreeState` gives its
integrability under `ν` (no junk value) and the convergence of its box means, which is exactly the limit argument of line 2748.

Difference from the original statement: the measure is any local-moment limit `ν` of the box probabilities instead of the
literal `freeState g λ`; the original form is recovered at `ν = freeState g λ` from `FreeStateLaw.Stmt`. -/
def FreeStateCorrelationsNonnegative.ofLimit.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam : ℝ) (ν : Measure Field),
    (∀ n : ℕ, IsProbabilityMeasure (boxGibbs g lam n)) →
    IsFreeState g lam ν → ∀ x : Site, 0 ≤ ∫ φ, φ 0 * φ x ∂ν

end Phi44
