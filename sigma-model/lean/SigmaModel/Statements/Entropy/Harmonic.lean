module

public import SigmaModel.Defs.Entropy.Polynomial
public import SigmaModel.Statements.Bg.Sphere.Harmonics

/-!
# Positive evaluations and traces
Nodes b.tilt.harmonicorthog and u.tilt.harmoniccone, P2:L5381–5397.
The assertion requires positive degree: at degree zero P = -1 is a counterexample.
-/

@[expose] public section

open MeasureTheory MvPolynomial

namespace SigmaModel

/-- Spherical harmonic orthogonality for scalar homogeneous harmonic polynomials
in ordinary Euclidean coordinates. Degree zero is included (P2:L5389–5393).
The sphere is compact, so the polynomial products are integrable. -/
def EntropyHarmonicOrthogonality.Stmt : Prop :=
  ∀ (n m k : ℕ), 3 ≤ n → m ≠ k →
    ∀ (P Q : MvPolynomial (Fin n) ℝ),
    P.IsHomogeneous m → Q.IsHomogeneous k →
    (∑ i : Fin n, pderiv i (pderiv i P)) = 0 →
    (∑ i : Fin n, pderiv i (pderiv i Q)) = 0 →
    (∫ q : Sph n, eval (fun i => (q : Amb n) i) P *
      eval (fun i => (q : Amb n) i) Q ∂sphUnif n) = 0

/-- The qualitative positive-evaluation assertion before the compactness step.
The admissible axes for the remaining vectors form an open set; the affine
coefficient must be parallel to every such axis (P2:L5386–5397). -/
def EntropyHarmonicSign.Stmt : Prop :=
  ∀ (n m : ℕ), 3 ≤ n → 0 < m →
    ∀ (A : Type*) [Fintype A] (P : MvPolynomial (A × Fin n) ℝ),
    P.IsHomogeneous m → (∀ a, profileLaplacian a P = 0) →
    (∀ u, AdmissibleProfile u → eval u P ≤ 0) → P = 0

/-- Finite positive evaluations together with traces bound the coefficient norm
uniformly over all homogeneous polynomials of the fixed positive degree.
P2:L5381–5385; the list is chosen before the polynomial. -/
def EntropyHarmonicCone.Stmt : Prop :=
  ∀ (n m k : ℕ), 3 ≤ n → 0 < m →
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Type*) [Fintype A], Fintype.card A = k →
        ∃ U : Finset (A × Fin n → ℝ),
          (∀ u ∈ U, AdmissibleProfile u) ∧
          ∀ P : MvPolynomial (A × Fin n) ℝ, P.IsHomogeneous m →
            rotorCoeffNorm P ≤ C *
              ((∑ u ∈ U, max (eval u P) 0) +
                ∑ a, rotorCoeffNorm (profileLaplacian a P))

end SigmaModel
