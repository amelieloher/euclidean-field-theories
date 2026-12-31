module

public import SigmaModel.Statements.Bg.Complex.Laguerre
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Stable polynomials for finite spin graphs

Node x.s1415.stable (L6387–L6398), and operators in e.mass.pde (L6418, L6447–L6460).
-/

@[expose] public section

open MvPolynomial

namespace SigmaModel

noncomputable section

/-- An edge list with one chosen orientation per bond. Opposite entries can also represent
parallel bonds. The theorems require distinct endpoints and nonnegative weights. -/
structure SpinGraph (V : Type*) where
  edges : Finset (V × V)
  weight : V × V → ℝ

/-- The graph assumptions of L6388. -/
def SpinGraph.Ferromagnetic {V : Type*} (g : SpinGraph V) : Prop :=
  ∀ e ∈ g.edges, e.1 ≠ e.2 ∧ 0 ≤ g.weight e

/-- Total coupling at a vertex. -/
def SpinGraph.incidentWeight {V : Type*} [DecidableEq V] (g : SpinGraph V) (i : V) : ℝ :=
  ∑ e ∈ g.edges.filter (fun e => e.1 = i ∨ e.2 = i), g.weight e

/-- The field coordinates, with dimension `d + 1`. -/
abbrev RotorPoly (V : Type*) (d : ℕ) := MvPolynomial (V × Fin (d + 1)) ℝ

/-- The signed bilinear form with diagonal `(1,-1,…,-1)`. -/
def lorentzPair {R : Type*} [Ring R] {d : ℕ} (x y : Fin (d + 1) → R) : R :=
  x 0 * y 0 - ∑ a : Fin d, x a.succ * y a.succ

/-- The quadratic form in L6390. -/
def lorentzSquare {R : Type*} [Ring R] {d : ℕ} (x : Fin (d + 1) → R) : R :=
  lorentzPair x x

/-- Closed product of the Lorentz cones. -/
def rotorCone (V : Type*) (d : ℕ) : Set (V × Fin (d + 1) → ℝ) :=
  {x | ∀ i : V, 0 ≤ x (i, 0) ∧ ∑ a : Fin d, x (i, a.succ) ^ 2 ≤ x (i, 0) ^ 2}

/-- The tube over the interior of the product cone. -/
def rotorTube (V : Type*) (d : ℕ) : Set (V × Fin (d + 1) → ℂ) :=
  {z | ∀ i : V, 0 < (z (i, 0)).im ∧ ∑ a : Fin d, (z (i, a.succ)).im ^ 2 < (z (i, 0)).im ^ 2}

/-- Stability for complex functions and entire limits. -/
def RotorStable {V : Type*} {d : ℕ} (f : (V × Fin (d + 1) → ℂ) → ℂ) : Prop :=
  ∀ z ∈ rotorTube V d, f z ≠ 0

/-- Stability for real polynomials. -/
def RotorPoly.Stable {V : Type*} {d : ℕ} (p : RotorPoly V d) : Prop :=
  RotorStable (fun z => aeval z p)

/-- The longitudinal direction E. -/
def rotorAxis (V : Type*) (d : ℕ) : V × Fin (d + 1) → ℝ :=
  fun j => if j.2 = 0 then 1 else 0

/-- Real roots on each longitudinal line. The zero polynomial fails this predicate. -/
def RotorPoly.RealAxisRoots {V : Type*} {d : ℕ} (p : RotorPoly V d) : Prop :=
  ∀ (x : V × Fin (d + 1) → ℝ) (s : ℂ),
    aeval (fun j => (x j : ℂ) + s * (rotorAxis V d j : ℂ)) p = 0 → s.im = 0

/-- The shifted specialization of one site factor. -/
def rotorSiteFactor {V : Type*} {d : ℕ} (i : V) (N : ℕ) (a : Fin (d + 1) → ℝ) :
    RotorPoly V d :=
  Polynomial.aeval (lorentzSquare (fun j => X (i, j) + C (a j)))
    (Bg.laguerreFactor ((d + 1 : ℕ) / 2 : ℝ) N)

/-- The initial polynomial of L6395. -/
def rotorProduct {V : Type*} [Fintype V] {d : ℕ} (N : V → ℕ) : RotorPoly V d :=
  ∏ i, rotorSiteFactor i (N i) 0

/-- The product of quadratic powers in the top homogeneous part. -/
def rotorTop {V : Type*} [Fintype V] {d : ℕ} (N : V → ℕ) : RotorPoly V d :=
  ∏ i, lorentzSquare (fun j : Fin (d + 1) => X (i, j)) ^ N i

/-- One coordinate derivative, as an endomorphism. -/
def rotorPartial {V : Type*} {d : ℕ} (j : V × Fin (d + 1)) :
    Module.End ℝ (RotorPoly V d) :=
  (pderiv j).toLinearMap

/-- The longitudinal directional derivative. -/
def rotorAxisDeriv {V : Type*} [Fintype V] (d : ℕ) : Module.End ℝ (RotorPoly V d) :=
  ∑ i : V, rotorPartial (i, (0 : Fin (d + 1)))

/-- The bilinear bond derivative at two sites, also evaluated on the diagonal. -/
def rotorBondDeriv {V : Type*} (d : ℕ) (i j : V) : Module.End ℝ (RotorPoly V d) :=
  rotorPartial (i, 0) * rotorPartial (j, 0) -
    ∑ a : Fin d, rotorPartial (i, a.succ) * rotorPartial (j, a.succ)

/-- The sum of the bond derivatives, weighted by the couplings. -/
def SpinGraph.bondOp {V : Type*} (g : SpinGraph V) (d : ℕ) :
    Module.End ℝ (RotorPoly V d) :=
  ∑ e ∈ g.edges, g.weight e • rotorBondDeriv d e.1 e.2

/-- The wave operator for the sum of the field derivatives over S. -/
def rotorWave {V : Type*} (d : ℕ) (S : Finset V) : Module.End ℝ (RotorPoly V d) :=
  ∑ i ∈ S, ∑ j ∈ S, rotorBondDeriv d i j

/-- The Euler operator centered by `a`, as in L6455. -/
def rotorEuler {V : Type*} [Fintype V] {d : ℕ} (a : V × Fin (d + 1) → ℝ)
    (p : RotorPoly V d) : RotorPoly V d :=
  ∑ j, (X j + C (a j)) * rotorPartial j p

/-- The signed exponential for a degree-lowering operator, as a finite sum. -/
def rotorExpNeg {σ : Type*} (D : Module.End ℝ (MvPolynomial σ ℝ))
    (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ k ∈ Finset.range (p.totalDegree + 1), ((-1 : ℝ) ^ k / k.factorial) • (D ^ k) p

/-- The operator in the deformation in L6418. -/
def SpinGraph.deformationOp {V : Type*} [Fintype V] (g : SpinGraph V) (d : ℕ)
    (δ t : ℝ) : Module.End ℝ (RotorPoly V d) :=
  δ • rotorAxisDeriv d ^ 2 + t • g.bondOp d

/-- The polynomial during the deformation in L6418. -/
def SpinGraph.deformation {V : Type*} [Fintype V] (g : SpinGraph V) {d : ℕ}
    (N : V → ℕ) (δ t : ℝ) : RotorPoly V d :=
  rotorExpNeg (g.deformationOp d δ t) (rotorProduct N)

/-- A factor at a finite centre or at a diverging centre. A nonzero constant is represented
by a constant affine power. Scalar normalizations are factored out of the product. -/
def RotorLimitFactor {V : Type*} {d : ℕ} (i : V) (N : ℕ)
    (p : RotorPoly V d) : Prop :=
  (∃ a, p = rotorSiteFactor i N a) ∨
    ∃ (c : ℝ) (l : Fin (d + 1) → ℝ),
      lorentzSquare l = 0 ∧ |c| + (∑ j, l j ^ 2).sqrt / 2 = 1 ∧
      p = (C c + ∑ j, C (l j) * X (i, j)) ^ N

/-- Products of the normalized site limits in L6438–L6445. -/
def RotorLimitProduct {V : Type*} [Fintype V] {d : ℕ} (N : V → ℕ)
    (p : RotorPoly V d) : Prop :=
  ∃ (c : ℝ) (pᵢ : V → RotorPoly V d),
    c ≠ 0 ∧ (∀ i, RotorLimitFactor i (N i) (pᵢ i)) ∧ p = c • ∏ i, pᵢ i

/-- A top homogeneous component which is a nonzero multiple of `rotorTop N`. -/
def RotorPoly.HasRotorLeading {V : Type*} [Fintype V] {d : ℕ}
    (p : RotorPoly V d) (N : V → ℕ) : Prop :=
  p.totalDegree = 2 * ∑ i, N i ∧
    ∃ c : ℝ, c ≠ 0 ∧ homogeneousComponent p.totalDegree p = c • rotorTop N

/-- Translating the field by a real centre. -/
def RotorPoly.translate {V : Type*} {d : ℕ}
    (p : RotorPoly V d) (x : V × Fin (d + 1) → ℝ) : RotorPoly V d :=
  aeval (fun j => X j + C (x j)) p

/-- The wave operator with the coefficients in the collision equation. -/
def SpinGraph.collisionOp {V : Type*} [Fintype V] (g : SpinGraph V) (d : ℕ)
    (N : V → ℕ) (δ t : ℝ) : Module.End ℝ (RotorPoly V d) :=
  g.deformationOp d δ t + ∑ i, (N i : ℝ) • rotorBondDeriv d i i

/-- The polarization of a real homogeneous quadratic. -/
def rotorPolar {V : Type*} {d : ℕ} (G : RotorPoly V d) (x y : V × Fin (d + 1) → ℝ) : ℝ :=
  (eval (x + y) G - eval x G - eval y G) / 2

/-- Real-root discriminant bound and cone sign of the quadratic in L6470–L6474. -/
def RotorConeQuadratic {V : Type*} {d : ℕ} (G : RotorPoly V d) : Prop :=
  let E := rotorAxis V d
  G.IsHomogeneous 2 ∧ eval E G = 1 ∧
    (∀ x, eval x G ≤ rotorPolar G E x ^ 2) ∧
    ∀ x ∈ rotorCone V d, 0 ≤ eval x G ∧ 0 ≤ rotorPolar G E x

end

end SigmaModel
