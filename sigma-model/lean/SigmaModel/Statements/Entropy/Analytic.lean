module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
public import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Logarithmic Taylor bounds
Nodes b.tilt.cumulant, b.tilt.analyticrectangle, u.tilt.loglower,
P2:L5251–5254, L5280–5282, L5353 and L5362–5368.
-/

@[expose] public section

open MeasureTheory Set

namespace SigmaModel

/-- Borel–Carathéodory on a fixed chain of disks inside the larger rectangle
(P2:L5280). The value at zero is real and nonnegative. -/
def EntropyRectangleBound.Stmt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℂ → ℂ) (B : ℝ), 0 ≤ B →
      let U : Set ℂ := {z | -1 < z.re ∧ z.re < 3 ∧ |z.im| < 3 * δ}
      DifferentiableOn ℂ F U →
      (∀ z ∈ U, (F z).re ≤ B) → (F 0).im = 0 → 0 ≤ (F 0).re →
      ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → |z.im| ≤ δ → ‖F z‖ ≤ C * B

/-- Two-constants estimate at the centre of the finite rectangle (P2:L5282).
One can use the real part of an explicit holomorphic hyperbolic-sine barrier.
The exponent is independent of the function and the two bounds. -/
def EntropyRectangleInterpolation.Stmt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧
    ∀ (F : ℂ → ℂ) (a b : ℝ), 0 < a → a ≤ b →
      let U : Set ℂ := {z | 0 < z.re ∧ z.re < 2 ∧ |z.im| < δ}
      let K : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ δ}
      DifferentiableOn ℂ F U → ContinuousOn F K →
      (∀ z ∈ K, ‖F z‖ ≤ b) →
      (∀ y : ℝ, |y| ≤ δ → ‖F (y * Complex.I)‖ ≤ a) →
      ‖F 1‖ ≤ a ^ ω * b ^ (1 - ω)

/-- The highest moment has coefficient one (the one-block partition in
Paper 1's cumulant definition). The lower-moment polynomial has weighted degree
m; the weight of its variable i is i+1. This permits the Hölder estimate for
approximate moment comparisons at P2:L5353, L5370. -/
def EntropyCumulantTriangular.Stmt : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ P : MvPolynomial (Fin (m - 1)) ℝ,
      (∀ a ∈ P.support, (∑ i ∈ a.support, (i.val + 1) * a i) = m) ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (f : X → ℝ), Measurable f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
        Bg.jointCumulant μ (fun _ : Fin m => f) =
          (∫ x, f x ^ m ∂μ) +
            MvPolynomial.eval (fun i => ∫ x, f x ^ (i.val + 1) ∂μ) P

/-- One-sided log MGF expansion with a high-moment remainder independent of
the pointwise bound of the test (P2:L5362–5368). The odd Taylor polynomial
gives a global lower bound for the exponential. -/
def EntropyLogLower.Stmt : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (Y : X → ℝ), Measurable Y → (∃ M : ℝ, ∀ x, |Y x| ≤ M) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      let s := 2 * m + 2
      let B := (1 + ∫ x, |Y x| ^ s ∂μ) ^ (1 / (s : ℝ))
      (∑ a ∈ Finset.Icc 1 m,
        Bg.jointCumulant μ (fun _ : Fin a => Y) * t ^ a / (a.factorial : ℝ)) -
          C * (t * B) ^ (m + 1) ≤ Real.log (∫ x, Real.exp (t * Y x) ∂μ)

/-- A mixed cumulant vanishes when the two nonempty groups have factorized
product moments on every subset (P2:L5251). Independence of the group arrays
supplies this factorization. The occurrence indices may repeat variables. -/
def EntropyCumulantIndependent.Stmt : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ) (Y : Fin p → Ω → ℂ) (A : Finset (Fin p)),
    A.Nonempty → A ≠ Finset.univ →
    (∀ i, Measurable (Y i)) → (∃ M : ℝ, ∀ i x, ‖Y i x‖ ≤ M) →
    (∀ S : Finset (Fin p), (∫ x, ∏ i ∈ S, Y i x ∂μ) =
      (∫ x, ∏ i ∈ S ∩ A, Y i x ∂μ) * (∫ x, ∏ i ∈ S \ A, Y i x ∂μ)) →
    Bg.jointCumulant μ Y = 0

/-- Uniform perturbation of the partition polynomial by its product moments.
The TV coupling with high moments provides the discrepancy bound in
P2:L5251–5254. The constant depends on the order and a moment bound only. -/
def EntropyCumulantPerturbation.Stmt : Prop :=
  ∀ (p : ℕ) (M : ℝ), 0 < p → 0 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ (X Z : Type*) [MeasurableSpace X] [MeasurableSpace Z]
      (μ : Measure X) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (Y : Fin p → X → ℂ) (Y' : Fin p → Z → ℂ) (ε : ℝ),
      0 ≤ ε →
      (∀ S : Finset (Fin p), Integrable (fun x => ∏ i ∈ S, Y i x) μ ∧
        Integrable (fun z => ∏ i ∈ S, Y' i z) ν ∧
        ‖∫ x, ∏ i ∈ S, Y i x ∂μ‖ ≤ M ∧ ‖∫ z, ∏ i ∈ S, Y' i z ∂ν‖ ≤ M ∧
        ‖(∫ x, ∏ i ∈ S, Y i x ∂μ) - (∫ z, ∏ i ∈ S, Y' i z ∂ν)‖ ≤ ε) →
      ‖Bg.jointCumulant μ Y - Bg.jointCumulant ν Y'‖ ≤ C * ε

end SigmaModel
