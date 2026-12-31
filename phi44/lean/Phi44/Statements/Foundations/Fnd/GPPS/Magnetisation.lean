module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
public import Mathlib.Order.Filter.Cofinite

/-! # Consequences of mixed-current connectivity for the free and plus states -/

@[expose] public section

open MeasureTheory Filter

namespace Phi44

open GPPS

/-- GPPS Lemma 6.6, p. 55, equations (6.5)–(6.6). At fixed positive
quartic coefficient and mass, if the mixed plus/free current percolates
from the block of x with positive probability, the free two-point function
from x has a strictly positive uniform lower bound over y. The free state
is read through its local limit predicate, including its moments.
The percolation event is measurable by GPPSMixedCurrentLimit.Stmt.
GPPS proves this by mixing, uniqueness of the infinite cluster, insertion
of full tanglings at the two sites and switching two copies of the xy moment. -/
def GPPSPercolationBoundsFreeCorrelation.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ (lam : ℝ) (ρ : TanglingFamily), IsTanglingLimit g lam ρ →
    ∀ P : Measure (TangledPair Site), IsMixedCurrentLimit g lam ρ P →
      ∀ ν : Measure Field, IsFreeState g lam ν → ∀ x : Site,
        0 < P (ReachesInfinity x) →
          ∃ c : ℝ, 0 < c ∧ ∀ y : Site, c ≤ ∫ φ, φ x * φ y ∂ν

/-- GPPS Theorem 1.2, second part, p. 4, (1.10)–(1.11), in the
magnetisation form of its final proof on p. 59. At fixed positive
quartic coefficient and mass the free and largest tempered measures
are those of phi44.tex lines 113 and 2755–2781. Arbitrarily small
absolute free two-point functions arbitrarily far away force zero
magnetisation of the largest state. The proof uses the switching
comparison (6.1), Lemma 6.6 and the Griffiths lower bound on plus
two-point functions. This is definitionally the predicate in the
Section 9 reduction used at phi44.tex line 2898. -/
def GPPSMagnetisation.Stmt : Prop :=
  ∀ g : ℝ, 0 < g → ∀ lam : ℝ, ∀ ν : Measure Field, IsFreeState g lam ν →
    (∀ ε > (0 : ℝ), ∃ᶠ x : Site in cofinite, |∫ φ, φ 0 * φ x ∂ν| ≤ ε) →
      ∀ γ : Measure Field, IsLargestTemperedGibbs g lam γ → (∫ φ, φ 0 ∂γ) = 0

end Phi44
