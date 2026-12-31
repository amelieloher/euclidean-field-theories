module

public import SigmaModel.Statements.Stable.TwoField
public import SigmaModel.Statements.Stable.Positivity
public import SigmaModel.Statements.Bg.Complex.NormEquiv
public import SigmaModel.Statements.Bg.Gauss2.Cumulants
public import SigmaModel.Statements.Bg.Sphere.Uniform

/-!
# Polynomial covariance comparison on finite graphs and on tori

Node p.mass.comparison, L6502–L6509 and L6511–L6555. All tests in its proof are
continuous bounded functions on a compact spin configuration space.
-/

@[expose] public section

open MeasureTheory MvPolynomial ProbabilityTheory

namespace SigmaModel

/-- The mixed cumulant bound in the two source directions (L6542–L6547). -/
def RotorDirectionalBound (m : ℕ) (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (g : SpinGraph V),
    g.Ferromagnetic → ∀ (A B : Finset V), Disjoint A B → A.card ≤ m → B.card ≤ m →
    ∀ v, RotorDirections (A ∪ B) (d := d) v →
    ∀ (k l : ℕ), 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ m →
      ‖Bg.jointCumulant (g.law (d + 1))
        (Fin.addCases (fun _ : Fin k => rotorDirectionalSource A v)
          (fun _ : Fin l => rotorDirectionalSource B v))‖ ≤
        C / ((d + 1 : ℕ) : ℝ) * ∑ x ∈ A, ∑ y ∈ B, g.correlation (d + 1) x y

/-- p.mass.comparison, L6542–L6547. Convert mixed derivatives from
`RotorMixedDerivatives.Stmt` on the sources in `RotorRestrictedFields` using
`Bg.JointCumulantDerivative.Stmt` and simultaneous orthogonal invariance from
`Bg.SphereUniform.Stmt`. The bounded sources have finite moments of every order.
Use nonnegative correlations from `RotorCorrelationNonnegative.Stmt`. -/
def RotorDirectionalCumulants.Stmt : Prop :=
  RotorRestrictedFields → Bg.JointCumulantDerivative.Stmt.{0,0} → Bg.SphereUniform.Stmt →
  RotorCorrelationNonnegative.Stmt →
  ∀ (m : ℕ) (C : ℝ), 0 < m → 0 < C → RotorMixedLogBound m C → RotorDirectionalBound m C

/-- Estimate for one mixed block of labelled coordinate factors (L6551–L6552).
The first k labels and the last l labels lie on A and B, with repetitions allowed. -/
def RotorCoordinateBound (m : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (V : Type) [Fintype V] [DecidableEq V] (g : SpinGraph V),
    g.Ferromagnetic → ∀ (A B : Finset V), Disjoint A B → A.card ≤ m → B.card ≤ m →
    ∀ (k l : ℕ), 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ m →
    ∀ (a : Fin k → A × Fin n) (b : Fin l → B × Fin n),
      ‖Bg.jointCumulant (g.law n)
        (Fin.addCases (fun i (q : Config V n) => ((q (a i).1 : Amb n) (a i).2 : ℂ))
          (fun j q => ((q (b j).1 : Amb n) (b j).2 : ℂ)))‖ ≤
        C / (n : ℝ) * ∑ x ∈ A, ∑ y ∈ B, g.correlation n x y

/-- p.mass.comparison, L6547–L6553. Use `Bg.JointCumulantLinearCombination.Stmt`
and `Bg.NormEquiv.Stmt` on the retained directions, whose count depends only on m.
The coordinate functions are continuous and bounded by one. -/
def RotorCoordinateCumulants.Stmt : Prop :=
  Bg.JointCumulantLinearCombination.Stmt.{0,0,0,0} → Bg.NormEquiv.Stmt →
  ∀ (m : ℕ) (C : ℝ), 0 < m → 0 < C → RotorDirectionalBound m C →
    ∃ K : ℝ, 0 < K ∧ RotorCoordinateBound m K

/-- Covariance bound on labelled monomials (L6549–L6555).
The containing sets can be larger than the monomial supports. -/
def RotorMonomialCovBound (m : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (V : Type) [Fintype V] [DecidableEq V] (g : SpinGraph V),
    g.Ferromagnetic → ∀ (A B : Finset V), Disjoint A B →
    ∀ (k l : ℕ), k ≤ m → l ≤ m → ∀ (a : Fin k → A × Fin n) (b : Fin l → B × Fin n),
      |covariance (fun q => ∏ i, (q (a i).1 : Amb n) (a i).2)
        (fun q => ∏ j, (q (b j).1 : Amb n) (b j).2) (g.law n)| ≤
        C / (n : ℝ) * ∑ x ∈ A, ∑ y ∈ B, g.correlation n x y

/-- p.mass.comparison, L6549–L6555. Use `Bg.LeonovShiryaev.Stmt` with two groups,
one mixed block from `RotorCoordinateCumulants.Stmt`, and probability-moment bounds
for the other blocks. `RotorCorrelationNonnegative.Stmt` extends actual supports to
containing sets and handles empty monomials. All factors are bounded and measurable. -/
def RotorMonomialCovariance.Stmt : Prop :=
  Bg.LeonovShiryaev.Stmt.{0,0} → RotorCorrelationNonnegative.Stmt →
  ∀ (m : ℕ) (C : ℝ), 0 < m → 0 < C → RotorCoordinateBound m C →
    ∃ K : ℝ, 0 < K ∧ RotorMonomialCovBound m K

/-- The covariance inequality at fixed degree and constant. The covariance is
sesquilinear on complex polynomials and specializes to the real covariance.
`Bg.spinPolynomial` gives continuous bounded tests on their finite sites. -/
def RotorPolynomialCovBound (m : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (V : Type) [Fintype V] [DecidableEq V] (g : SpinGraph V),
    g.Ferromagnetic → ∀ (A B : Finset V), Disjoint A B →
    ∀ (𝕜 : Type) [RCLike 𝕜] (p : MvPolynomial (A × Fin n) 𝕜)
      (q : MvPolynomial (B × Fin n) 𝕜), p.totalDegree ≤ m → q.totalDegree ≤ m →
      let f := Bg.spinPolynomial A p
      let h := Bg.spinPolynomial B q
      ‖(∫ ω, star (f ω) * h ω ∂g.law n) -
        star (∫ ω, f ω ∂g.law n) * (∫ ω, h ω ∂g.law n)‖ ≤
        C / (n : ℝ) * rotorCoeffNorm p * rotorCoeffNorm q *
          ∑ x ∈ A, ∑ y ∈ B, g.correlation n x y

/-- p.mass.comparison, L6501 and L6554–L6555. Expand the two polynomials into
coordinate monomials and apply `RotorMonomialCovBound` term by term. Integrability
follows from bounded continuous monomials and finiteness of the law. -/
def RotorPolynomialReduction.Stmt : Prop :=
  ∀ (m : ℕ) (C : ℝ), 0 < C → RotorMonomialCovBound m C → RotorPolynomialCovBound m C

/-- p.mass.comparison, L6502–L6509 and L6511–L6555. The covariance constant depends
only on m. See `RotorMixedDerivatives.Stmt`, `RotorDirectionalCumulants.Stmt`,
`RotorCoordinateCumulants.Stmt`, `RotorMonomialCovariance.Stmt` and
`RotorPolynomialReduction.Stmt`. The only integrals are of bounded continuous
polynomial tests under the graph probability law. -/
def PolynomialComparison.Stmt : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ RotorPolynomialCovBound m C

/-- p.mass.comparison (L6502–L6509) on a torus. Used by p.mass.cylinder for the tests on two rows (L6572) and
by `PlanePolynomialComparison` for the unfolded plane tests of u.s1415.edge (L6612). The tests are polynomials
in the spins at the sites `a i` and `b j`, the reductions of the supports. `C` is chosen before the dimension,
the sides and the coupling. Apply `PolynomialComparison` to the graph of `RotorTorusLaw`. -/
def TorusPolynomialComparison.Stmt : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (t w : ℕ) [NeZero t] [NeZero w],
    3 ≤ t → 3 ≤ w → ∀ β : ℝ, 0 ≤ β →
    ∀ (I J : Type) [Fintype I] [Fintype J] (a : I → Site t w) (b : J → Site t w),
      Function.Injective a → Function.Injective b → (∀ i j, a i ≠ b j) →
    ∀ (𝕜 : Type) [RCLike 𝕜] (p : MvPolynomial (I × Fin n) 𝕜) (q : MvPolynomial (J × Fin n) 𝕜),
      p.totalDegree ≤ m → q.totalDegree ≤ m →
      let f := fun ω : Config (Site t w) n =>
        p.eval fun xi => (RCLike.ofReal ((ω (a xi.1) : Amb n) xi.2) : 𝕜)
      let h := fun ω : Config (Site t w) n =>
        q.eval fun xi => (RCLike.ofReal ((ω (b xi.1) : Amb n) xi.2) : 𝕜)
      ‖(∫ ω, star (f ω) * h ω ∂torusLaw β t w n) -
        star (∫ ω, f ω ∂torusLaw β t w n) * (∫ ω, h ω ∂torusLaw β t w n)‖ ≤
        C / (n : ℝ) * rotorCoeffNorm p * rotorCoeffNorm q *
          ∑ i, ∑ j, ∫ ω, inner ℝ (ω (a i) : Amb n) (ω (b j)) ∂torusLaw β t w n

end SigmaModel
