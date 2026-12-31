module

public import SigmaModel.Defs.Reflection.Limits
public import SigmaModel.Statements.Stable.Comparison

/-!
# p.mass.comparison on the plane (L6502–L6509, L6612)

The finite-graph comparison of `Statements.Stable.Comparison` passes to the dyadic local limits.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- p.mass.comparison (L6502–L6509) on a dyadic plane limit. Used by u.s1415.edge at L6612, in
`PlanePolynomialMoments`. Apply `TorusPolynomialComparison` along the sides of the limit, where the reductions
of the two supports are injective and disjoint from some side on. All tests are continuous. -/
def PlanePolynomialComparison.Stmt : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 3 ≤ n) (β : ℝ), 0 ≤ β →
    ∀ (μ : ProbabilityMeasure (Config (Site 0 0) n)),
    IsDyadicPlaneLimit (by omega : 0 < n) β μ →
    ∀ (A B : Finset (Site 0 0)), Disjoint A B →
    ∀ (p : MvPolynomial (A × Fin n) ℝ) (q : MvPolynomial (B × Fin n) ℝ),
      p.totalDegree ≤ m → q.totalDegree ≤ m →
      |(∫ ω, Bg.spinPolynomial A p ω * Bg.spinPolynomial B q ω ∂μ.1) -
        (∫ ω, Bg.spinPolynomial A p ω ∂μ.1) * (∫ ω, Bg.spinPolynomial B q ω ∂μ.1)| ≤
        C / (n : ℝ) * rotorCoeffNorm p * rotorCoeffNorm q *
          ∑ x ∈ A, ∑ y ∈ B, ∫ ω, inner ℝ (ω x : Amb n) (ω y) ∂μ.1

end SigmaModel
