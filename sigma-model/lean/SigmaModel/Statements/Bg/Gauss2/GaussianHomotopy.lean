module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import SigmaModel.Statements.Bg.Gauss2.Basic

/-!
# b.gaussian-homotopy

`e.lift.gauss` and `e.lift.series` use the scalar-angle homotopy of the s1011 survey,
in place of the time integral at L3906–3912 and L3933–3948.
`e.lift.velocity` uses degree reduction in the coordinates and parameters (L4032–4042).
`u.s1011.pin-tensor` uses the constant and affine cases (L4463–4493).
The input is the positive covariance P and the mean from the chart at L3906 or survey
Section 3, with smooth polynomial growth from L3965–3973.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.Bg

noncomputable section

/-- The vector-to-two-vector angle integral with the ordered wedge convention. -/
def gaussianG1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (m : ι → ℝ) (F : (ι → ℝ) → ι → ℝ)
    (z : ι → ℝ) (i j : ι) : ℝ :=
  ∫ θ in Set.Ioc 0 (Real.pi / 2), Real.cos θ *
    ∫ ζ, wedgeCoeffs ζ (F (gaussianAngle m z ζ θ)) i j ∂gaussianCoords 0 P

/-- Scalar homotopy with its mean projection, including integrability and preservation
of the class of smooth functions with polynomial growth at every derivative order. -/
def GaussianHomotopyScalar.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (m : ι → ℝ)
    (f : (ι → ℝ) → ℝ), P.PosDef → HasPolynomialJets f →
    Integrable f (gaussianCoords m P) ∧
    (∀ i, HasPolynomialJets (fun z => gaussianG0 P m f z i)) ∧
    ∀ z,
      coordDiv (gaussianScore m P) (gaussianG0 P m f) z =
        f z - ∫ x, f x ∂gaussianCoords m P

/-- Vector homotopy, with zero mean projection in degree one. The score on the
left is for the chosen P. The discrepancy from the chart precision in the s1011
survey is inserted as a score contraction in the series identity. -/
def GaussianHomotopyVector.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (m : ι → ℝ)
    (F : (ι → ℝ) → ι → ℝ), P.PosDef → (∀ i, HasPolynomialJets (fun z => F z i)) →
    let s := gaussianScore m P
    HasPolynomialJets (coordDiv s F) ∧
    (∀ i j, HasPolynomialJets (fun z => gaussianG1 P m F z i j)) ∧
    ∀ z i,
      coordDivTwo s (gaussianG1 P m F) z i + gaussianG0 P m (coordDiv s F) z i = F z i

/-- The integrability and Gaussian integration by parts for individual angles.
The covariance entries join a new label to a differentiated argument (L3958,
L4042). Multiplying by the extra cosine gives the vector coefficient formula. -/
def GaussianAngleDerivative.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    (f : (ι → ℝ) → ℝ), P.PosDef → HasPolynomialJets f →
    let ν := gaussianCoords 0 P
    let a := gaussianAngle m z
    ∀ i,
      IntegrableOn (fun θ => ∫ ζ, ζ i * f (a ζ θ) ∂ν) (Set.Ioc 0 (Real.pi / 2)) ∧
      ∀ θ,
        Integrable (fun ζ => ζ i * f (a ζ θ)) ν ∧
        (∀ j, Integrable (fun ζ => coordDeriv j f (a ζ θ)) ν) ∧
        (∫ ζ, ζ i * f (a ζ θ) ∂ν) =
          Real.sin θ * ∑ j, P i j * ∫ ζ, coordDeriv j f (a ζ θ) ∂ν

/-- `GaussianHomotopyDegree` with the coefficients. The weights `u, v` are exponentials of the distance
to a fixed site; the two sums over them say that `P` and `B` decay at that rate. C depends only on the
degree and on K, so the bound does not see the number of sites (L4026, L4042). -/
def GaussianHomotopyDegree.Stmt : Prop :=
  ∀ (D : ℕ) (K : ℝ), 1 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
      (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (p : MvPolynomial (ι ⊕ κ) ℝ),
      P.PosDef → (∀ i, 1 ≤ u i) → (∀ k, 1 ≤ v k) →
      (∀ j, ∑ i, u i * |P i j| ≤ K * u j) → (∀ i, ∑ k, |B i k| * v k ≤ K * u i) →
      p.totalDegree ≤ D →
      let N := fun r : MvPolynomial (ι ⊕ κ) ℝ =>
        ∑ α ∈ r.support, |r.coeff α| * α.prod fun s e => (Sum.elim u v s) ^ e
      ∃ q : ι → MvPolynomial (ι ⊕ κ) ℝ,
        (∀ i, (q i).totalDegree ≤ p.totalDegree - 1 ∧ (p.totalDegree = 0 → q i = 0)) ∧
        (∀ (i : ι) (z : ι → ℝ) (w : κ → ℝ),
          gaussianG0 P (B *ᵥ w) (fun x => p.eval (Sum.elim x w)) z i = (q i).eval (Sum.elim z w)) ∧
        ∑ i, u i * N (q i) ≤ C * N p

/-- The affine two-vector coefficient of the scalar-angle version of L4482.
The half is the integral of cos times sin. A constant term contributes zero. -/
def GaussianHomotopyAffine.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (P M : Matrix ι ι ℝ) (m a z : ι → ℝ),
    P.PosDef →
    ∀ i j, gaussianG1 P m (fun x => a + M *ᵥ x) z i j =
      ((1 / 2 : ℝ) • (P * Mᵀ - M * P)) i j

end

/-- Closure of the class of the homotopy, for the algebra on which `WedgeContraction` is read. -/
def HasPolynomialJetsAlgebra.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : (ι → ℝ) → ℝ),
    HasPolynomialJets f → HasPolynomialJets g →
    HasPolynomialJets (f + g) ∧ HasPolynomialJets (f * g) ∧
      (∀ c : ℝ, HasPolynomialJets fun _ : ι → ℝ => c) ∧ (∀ i, HasPolynomialJets fun z : ι → ℝ => z i) ∧
      ∀ i, HasPolynomialJets (coordDeriv i f)

end SigmaModel.Bg
