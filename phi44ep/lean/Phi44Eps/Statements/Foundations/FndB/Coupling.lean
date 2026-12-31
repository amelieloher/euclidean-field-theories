module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Defs.S5.Moments

/-!
# Ordered couplings and association

Background for Section 16 (paper `paper/phi44eps.tex`, lines 6119–6123, 6148–6155, 6683, 6695; survey rows B12, B13).
* `OrderedCoupling.Stmt` replaces the theorem of Strassen [Str], which the paper cites. It is the transform of the quantiles, site by site, and it couples the laws for all fields `h` at once.
* `DiffusionAssociation.Stmt` is the association of the law of an observation, from the semigroup. The theorem of Pitt on Gaussian laws is not needed.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-- **An ordered coupling of all fields** (background; line 6119: "By Strassen's theorem the spins under `𝔼_{R,h}` and `𝔼_{R,h''}` have a coupling with `φ ≤ φ''`"). For a finite ferromagnet there are random fields `T(h)`, `h ∈ ℝ^X`,
on one probability space such that `T(h)` has the law with the field `h`, and `T(h) ≤ T(h')` at every site if `h ≤ h'`. The map `(h, ω) ↦ T(h)(ω)` is measurable, so `h` may be random as well. -/
def OrderedCoupling.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : (X → ℝ) → Ω → X → ℝ), IsProbabilityMeasure P ∧ Measurable (fun p : (X → ℝ) × Ω => T p.1 p.2) ∧
      (∀ h, HasLaw (T h) (ferroLaw g b J h) P) ∧ ∀ ω, ∀ h h' : X → ℝ, h ≤ h' → T h ω ≤ T h' ω

/-- **Association from the semigroup** (background; lines 6148–6155). Let the entries of the mobility `D = Bᵀ B` be nonnegative, and let the entries of `D ∂²U(φ)` off the diagonal be at most zero. Then two increasing functions in
`L²` of the law `e^{-U}` have a nonnegative covariance. By `ObservationEnergy.Stmt` this contains the law of every observation. -/
def DiffusionAssociation.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → IsGibbsEnergy U → (∀ x y, 0 ≤ (Bᵀ * B) x y) →
    (∀ φ x y, x ≠ y → (Bᵀ * B * spinHessian U φ) x y ≤ 0) →
    ∀ F G : (X → ℝ) → ℝ, Monotone F → Monotone G → MemLp F 2 (gibbsMeasure U) → MemLp G 2 (gibbsMeasure U) → 0 ≤ cov[F, G; gibbsMeasure U]

end Phi44Eps
