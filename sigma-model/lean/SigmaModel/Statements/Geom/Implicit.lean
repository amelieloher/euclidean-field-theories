module

public import SigmaModel.Defs.Geom.Implicit
public import SigmaModel.Statements.Bg.Kernels.CombesThomas

/-!
# b.cpt.weighted-implicit, P2:L1046–1053

Three separate steps: invert and contract uniformly, then differentiate the root
locally in its parameters. The sum-bound function is fixed before the volume
and controls all smaller exponential rates used in the convolutions.
-/

@[expose] public section

open scoped ContDiff Matrix

namespace SigmaModel

/-- Conversion of the coercivity, decay, and small Hessian error into a uniform
inverse estimate. P2:L1049. Apply Bg.CombesThomas to real matrices via complexification.
The perturbed matrix need not be symmetric. -/
def WeightedHessianInverse.Stmt : Prop :=
  ∀ (C a γ κ : ℝ), 0 < C → 0 < a → 0 < γ → 0 < κ →
    ∃ ε b M : ℝ, 0 < ε ∧ 0 < b ∧ 0 < M ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] [PseudoMetricSpace X],
    ∀ (A B : Matrix X X ℝ), A.IsSymm →
      (∀ v : X → ℝ, γ * (∑ x, (v x) ^ 2) ≤ ∑ x, v x * (A *ᵥ v) x) →
      (∀ x y, |A x y| ≤ C * Real.exp (-a * dist x y)) →
      (∀ x : X, ∑ y : X, Real.exp (-(a / 4) * dist x y) ≤ κ) →
      (∀ x y, |B x y - A x y| ≤ ε * Real.exp (-a * dist x y)) →
        IsUnit B ∧ ∀ x y, |B⁻¹ x y| ≤ M * Real.exp (-b * dist x y)

/-- Sup-norm contraction at fixed parameters, P2:L1049–1051.
The reference inverse row sum and the error in absolute row sums can be
obtained from the previous estimate and the exponential site counts. -/
def ImplicitBallRoot.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X],
    ∀ (r N : ℝ), 0 < r → 0 < N →
    ∀ (A : Matrix X X ℝ), IsUnit A →
      (∀ x, ∑ y, |A⁻¹ x y| ≤ N) →
    ∀ (F : (X → ℝ) → X → ℝ), ContDiffOn ℝ 1 F (Metric.ball 0 (2 * r)) →
      ‖F 0‖ ≤ r / (4 * N) →
      (∀ z ∈ Metric.closedBall 0 r, ∀ x,
        ∑ y, |fderiv ℝ F z (Pi.single y 1) x - A x y| ≤ 1 / (2 * N)) →
      ∃ z ∈ Metric.ball 0 r, F z = 0 ∧ ‖z‖ ≤ 2 * N * ‖F 0‖ ∧
        ∀ w ∈ Metric.closedBall 0 r, F w = 0 → w = z

/-- P2:L1053. Differentiate the force equation through order three.
Uniform inverse estimates are needed only at the actual roots, which are
strictly inside the ball; the local uniqueness supplies a smooth branch.
The output rate includes the root label and every parameter label. -/
def WeightedImplicitDerivatives.Stmt : Prop :=
  ∀ (C a M b : ℝ), 0 < C → 0 < a → 0 < M → 0 < b →
  ∀ κ : ℝ → ℝ, (∀ s > 0, 0 < κ s) →
  ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace (X ⊕ Y)],
    (∀ s > 0, ∀ i : X ⊕ Y, ∑ j : X ⊕ Y, Real.exp (-s * dist i j) ≤ κ s) →
    ∀ (r : ℝ), 0 < r → ∀ U : Set (Y → ℝ), IsOpen U →
    ∀ (F : ((X → ℝ) × (Y → ℝ)) → X → ℝ),
    ContDiffOn ℝ ∞ F (Metric.ball 0 (2 * r) ×ˢ U) →
    ∀ (z : (Y → ℝ) → X → ℝ),
      (∀ p ∈ U, z p ∈ Metric.ball 0 r ∧ F (z p, p) = 0 ∧
        ∀ w ∈ Metric.closedBall 0 r, F (w, p) = 0 → w = z p) →
      (∀ p ∈ U, IsUnit (implicitHessian F (z p, p)) ∧ ∀ x y,
        |(implicitHessian F (z p, p))⁻¹ x y| ≤
          M * Real.exp (-b * dist (Sum.inl x : X ⊕ Y) (Sum.inl y))) →
      (∀ p ∈ U, ∀ (k : ℕ), 1 ≤ k → k ≤ 3 → ∀ x (j : Fin k → X ⊕ Y),
        let labels : Fin (k + 1) → X ⊕ Y := Fin.cons (Sum.inl x) j
        ∀ s t : Fin (k + 1),
          |implicitPartial F (z p, p) x k j| ≤
            C * Real.exp (-a * dist (labels s) (labels t))) →
      ContDiffOn ℝ ∞ z U ∧
      ∀ p ∈ U, ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ x (j : Fin k → Y),
        let labels : Fin (k + 1) → X ⊕ Y := Fin.cons (Sum.inl x) (fun i => Sum.inr (j i))
        ∀ s t : Fin (k + 1),
          |(iteratedFDerivWithin ℝ k z U p (fun i => Pi.single (j i) 1)) x| ≤
            D * Real.exp (-c * dist (labels s) (labels t))

end SigmaModel

