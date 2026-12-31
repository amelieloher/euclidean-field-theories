module

public import SigmaModel.Statements.Stable.Limit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.BranchLogRoot

/-!
# Magnetic transform restrictions
Node b.tilt.stableline, P2:L5263–5279. Inactive fields require Hurwitz separately
for the transform and the approximants. Paper 1's rotorTube retains its strict
meaning. The polynomial at the origin must be nonzero even if the degree drops.
-/

@[expose] public section

open Filter MvPolynomial Set
open scoped Topology

namespace SigmaModel

/-- Extension of stability to fields with some vertices entirely inactive.
The origin value excludes the identically zero restricted function. P2:L5263. -/
def EntropyInactiveFields.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type*) [Fintype V]
    (F : (V × Fin (d + 1) → ℂ) → ℂ),
    Differentiable ℂ F → RotorStable F → F 0 ≠ 0 →
    ∀ z : V × Fin (d + 1) → ℂ,
      (∀ i : V, (∀ a : Fin (d + 1), z (i, a) = 0) ∨
        (0 < (z (i, 0)).im ∧
          ∑ a : Fin d, (z (i, a.succ)).im ^ 2 < (z (i, 0)).im ^ 2)) →
      F z ≠ 0

/-- Real restrictions through zero with active directions strictly inside the
cone, allowing zero directions on inactive sites (P2:L5268). Constants are allowed. -/
def EntropyRealRootRestriction.Stmt : Prop :=
  ∀ (d : ℕ) (V : Type*) [Fintype V] (p : RotorPoly V d),
    p.Stable → MvPolynomial.eval 0 p ≠ 0 →
    ∀ v : V × Fin (d + 1) → ℝ,
      (∀ i : V, (∀ a : Fin (d + 1), v (i, a) = 0) ∨
        (0 < v (i, 0) ∧ ∑ a : Fin d, v (i, a.succ) ^ 2 < v (i, 0) ^ 2)) →
      ∀ s : ℂ, aeval (fun j => s * (v j : ℂ)) p = 0 → s.im = 0

/-- Normalized even real-rooted polynomials have positive paired-root factors
on the imaginary axis (P2:L5268–5270). Multiplicity is retained by Fin indexing. -/
def EntropyRootPairs.Stmt : Prop :=
  ∀ p : Polynomial ℝ, p.eval 0 = 1 →
    (∀ z : ℂ, Polynomial.aeval (-z) p = Polynomial.aeval z p) →
    (∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) →
    ∃ (k : ℕ) (r : Fin k → ℝ), (∀ i, 0 < r i) ∧
      ∀ z : ℂ, Polynomial.aeval z p = ∏ i, (1 - z ^ 2 / (r i : ℂ) ^ 2)

/-- Normalized analytic logarithm on the open rectangle at P2:L5263–5266.
On the imaginary segment its value is the real logarithm whenever the transform
there is positive real. The chosen branch is fixed by its real value at zero. -/
def EntropyRectangleLog.Stmt : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ F : ℂ → ℂ,
    let U : Set ℂ := {z | -1 < z.re ∧ z.re < 3 ∧ |z.im| < 3 * δ}
    DifferentiableOn ℂ F U → (∀ z ∈ U, F z ≠ 0) →
    F 0 = (F 0).re → 0 < (F 0).re →
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
      (∀ z ∈ U, Complex.exp (G z) = F z) ∧ G 0 = Real.log (F 0).re ∧
      ((∀ y : ℝ, |y| ≤ δ →
        F (y * Complex.I) = (F (y * Complex.I)).re ∧ 0 < (F (y * Complex.I)).re) →
        ∀ y : ℝ, |y| ≤ δ → G (y * Complex.I) = Real.log (F (y * Complex.I)).re)

/-- The normalised limits of real-rooted, even polynomials, along the imaginary
axis, give the log Taylor error and sub-Gaussian bound at P2:L5270–5279.
Derivatives use the logarithm near zero only, where the normalized transform
has value one. The entire limit is the characteristic transform in the real
cone direction; setting its argument to -it makes it the real MGF. The derivatives of the
logarithm at zero are real, so the last bound is one for the complex modulus (P2:L5271–5273). -/
def EntropyRootLogLimit.Stmt : Prop :=
  ∀ (p : ℕ → Polynomial ℝ) (F : ℂ → ℂ),
    (∀ j, (p j).eval 0 = 1 ∧
      (∀ z : ℂ, Polynomial.aeval (-z) (p j) = Polynomial.aeval z (p j)) ∧
      ∀ z : ℂ, Polynomial.aeval z (p j) = 0 → z.im = 0) →
    TendstoLocallyUniformly (fun j z => Polynomial.aeval z (p j)) F atTop →
    let G := fun z : ℂ => Complex.log (F (-Complex.I * z))
    (∀ k : ℕ, (iteratedDeriv k G 0).im = 0) ∧
    (∀ t : ℝ, F (-Complex.I * t) = (F (-Complex.I * t)).re ∧
      1 ≤ (F (-Complex.I * t)).re) ∧
    (∀ t : ℝ, Real.log (F (-Complex.I * t)).re ≤
      (iteratedDeriv 2 G 0).re * t ^ 2 / 2) ∧
    ∀ (l : ℕ) (t : ℝ),
      |Real.log (F (-Complex.I * t)).re -
        ∑ k ∈ Finset.range (2 * l + 1),
          (iteratedDeriv k G 0).re * t ^ k / (k.factorial : ℝ)| ≤
      |(iteratedDeriv (2 * l + 2) G 0).re| * t ^ (2 * l + 2) /
        ((2 * l + 2).factorial : ℝ)

end SigmaModel
