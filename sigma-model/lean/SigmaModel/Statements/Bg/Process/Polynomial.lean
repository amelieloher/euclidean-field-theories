module

public import SigmaModel.Statements.Bg.Process.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# b.sphere-heat

The free heat flow on polynomials (L224–L226). A sum of squares of linear vector fields maps the
polynomials of degree at most D into themselves, so the flow on them is a finite-dimensional matrix
exponential. The maximum principle on a compact invariant set gives positivity and the contraction, and
density of polynomials gives the semigroup on C(K). `SpinPolynomialHeat` is the case of the product
of the spheres. Polynomials are the only test functions that a flow has to preserve.
-/

@[expose] public section

open scoped NNReal BigOperators

namespace SigmaModel.Bg

noncomputable section

/-- A polynomial restricted to a subset of coordinate space. -/
def linearHeatEval {κ : Type*} {K : Set (κ → ℝ)} (p : MvPolynomial κ ℝ) : C(K, ℝ) :=
  ⟨fun x => p.eval x.1, (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩

/-- Polynomial representative of one linear vector field. -/
def linearHeatDeriv {κ : Type*} [Fintype κ] [DecidableEq κ] (A : (κ → ℝ) →L[ℝ] (κ → ℝ))
    (p : MvPolynomial κ ℝ) : MvPolynomial κ ℝ :=
  ∑ i, (∑ j, MvPolynomial.C (A (Pi.single j 1) i) * MvPolynomial.X j) * MvPolynomial.pderiv i p

/-- The derivative does not raise the degree and agrees with ambient differentiation. Mathlib supplies the
finite-dimensional space `MvPolynomial.restrictTotalDegree`. -/
def LinearHeatDeriv.Stmt : Prop :=
  ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (A : (κ → ℝ) →L[ℝ] (κ → ℝ)) (p : MvPolynomial κ ℝ),
    (linearHeatDeriv A p).totalDegree ≤ p.totalDegree ∧
      ∀ v, (linearHeatDeriv A p).eval v = fderiv ℝ (fun w : κ → ℝ => p.eval w) v (A v)

/-- The finite-degree orbit solves a finite-dimensional linear ODE. The maximum principle bounds its
supremum norm on K by the initial norm, and preserves nonnegative restrictions. Representatives can
vary, even for polynomials that vanish identically on K. -/
def LinearPolynomialFlow.Stmt : Prop :=
  ∀ {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] (K : Set (κ → ℝ))
    (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)),
    ∀ hK : IsCompact K,
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    (∀ i (t : ℝ) x, x ∈ K → NormedSpace.exp (t • A i) x ∈ K) →
    ∀ (D : ℕ) (p : MvPolynomial κ ℝ), p.totalDegree ≤ D →
      ∃! u : ℝ → C(K, ℝ), u 0 = linearHeatEval p ∧
        (∀ t, ∃ q : MvPolynomial κ ℝ, q.totalDegree ≤ D ∧
          u t = linearHeatEval q ∧
          HasDerivAt u (linearHeatEval (∑ i, linearHeatDeriv (A i) (linearHeatDeriv (A i) q))) t) ∧
        (∀ t, 0 ≤ t → ‖u t‖ ≤ ‖linearHeatEval (K := K) p‖) ∧
        ((∀ x : K, 0 ≤ p.eval x.1) → ∀ t, 0 ≤ t → ∀ x, 0 ≤ u t x)

/-- Free heat on a compact set preserved by the given flows, with its polynomial orbits: a polynomial stays
a polynomial of no larger degree, and the orbit solves the heat equation at every time. From
`LinearPolynomialFlow` and the density of polynomials (Stone–Weierstrass). -/
def LinearPolynomialHeat.Stmt : Prop :=
  ∀ {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] (K : Set (κ → ℝ))
    (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)),
    ∀ hK : IsCompact K,
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    (∀ i (t : ℝ) x, x ∈ K → NormedSpace.exp (t • A i) x ∈ K) →
    ∃ P : ℝ≥0 → C(K, ℝ) →L[ℝ] C(K, ℝ), IsProcessFeller P ∧
      ∀ p : MvPolynomial κ ℝ, ∃ q : ℝ → MvPolynomial κ ℝ, q 0 = p ∧
        (∀ t : ℝ≥0, P t (linearHeatEval p) = linearHeatEval (q t)) ∧
        ∀ t : ℝ, (q t).totalDegree ≤ p.totalDegree ∧
          HasDerivAt (fun s => linearHeatEval (K := K) (q s))
            (linearHeatEval (∑ i, linearHeatDeriv (A i) (linearHeatDeriv (A i) (q t)))) t

/-- A polynomial in the coordinates of all spins, as an ambient function. -/
def coordPoly {ι : Type*} {n : ℕ} (p : MvPolynomial (ι × Fin n) ℝ) (v : ι → Amb n) : ℝ :=
  p.eval fun xi => v xi.1 xi.2

/-- Its restriction to configurations. -/
def spinPoly {ι : Type*} {n : ℕ} (p : MvPolynomial (ι × Fin n) ℝ) : C(Config ι n, ℝ) :=
  ⟨fun q => coordPoly p (ambientConfig q), by
    simp only [coordPoly, MvPolynomial.eval_eq, ambientConfig]
    fun_prop⟩

/-- Free heat on the product of spheres with its polynomial orbits (L224–L226). It is `LinearPolynomialHeat`
for the set of configurations and the rotation fields (x, a), in the coordinates of the spins. No average over
rotations is needed. -/
def SpinPolynomialHeat.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ),
    ∃ P : ℝ≥0 → C(Config ι n, ℝ) →L[ℝ] C(Config ι n, ℝ), IsProcessFeller P ∧
      ∀ p : MvPolynomial (ι × Fin n) ℝ, ∃ q : ℝ → MvPolynomial (ι × Fin n) ℝ, q 0 = p ∧
        (∀ t : ℝ≥0, P t (spinPoly p) = spinPoly (q t)) ∧
        ∀ t : ℝ, (q t).totalDegree ≤ p.totalDegree ∧ ∃ g : MvPolynomial (ι × Fin n) ℝ,
          (∀ v, coordPoly g v = freeSpinGen (coordPoly (q t)) v) ∧
          HasDerivAt (fun s => spinPoly (q s)) (spinPoly g) t

end

end SigmaModel.Bg
