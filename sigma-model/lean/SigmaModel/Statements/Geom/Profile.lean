module

public import SigmaModel.Defs.Geom.Profile
public import Mathlib.LinearAlgebra.Determinant

/-!
# b.del.profile, P2:L3960–3990, L4039–4049, L4129–4152, L4508–4514

The same literal profile handles arbitrary centre, phase and reflected orientation.
The cutoff estimates are uniform over anisotropic linear charts in a bounded
condition-number family with both operator norms bounded.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace SigmaModel

/-- P2:L3961–3963 and L3997. Unit length and exact uncut chord formula,
including t = 0 at noncentral lattice sites. -/
def InsertionProfileChord.Stmt : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ x y : E2,
    (0 < t ∨ x ≠ 0) → (0 < t ∨ y ≠ 0) →
    let q := insertionProfile (fun _ => 1) 1 t (ContinuousLinearEquiv.refl ℝ E2)
    ‖q x‖ = 1 ∧
    ‖q x - q y‖ ^ 2 / 2 =
      2 * t ^ 2 * ‖x - y‖ ^ 2 / ((t ^ 2 + ‖x‖ ^ 2) * (t ^ 2 + ‖y‖ ^ 2))

/-- P2:L3978, L4511–4514, and L4131–4144. Positive scale joint smoothness,
constant exterior, and bounds used in Taylor expansion and motion of profiles. -/
def InsertionProfileRegular.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ K : ℝ, 1 ≤ K → ∀ D : ℝ, 1 ≤ D →
    ∃ C : ℝ, 0 < C ∧ ∀ A : E2 ≃L[ℝ] E2,
      ‖A.toContinuousLinearMap‖ ≤ K → ‖A.symm.toContinuousLinearMap‖ ≤ K →
      ContDiffOn ℝ ∞ (fun p : ℝ × E2 => insertionProfile ψ (D * p.1) p.1 A p.2)
        {p | 0 < p.1} ∧
      ∀ t : ℝ, 0 < t →
        let q := insertionProfile ψ (D * t) t A
        (∀ x, ‖q x‖ = 1) ∧
        (∀ x, 2 * D * t ≤ ‖x‖ → q x = EuclideanSpace.single 2 1) ∧
        (∀ (k : ℕ), 1 ≤ k → k ≤ 3 → ∀ x,
          ‖iteratedFDeriv ℝ k q x‖ ≤ C / t ^ k) ∧
        (∀ x, ‖deriv (fun s => insertionProfile ψ (D * s) s A x) t‖ ≤ C / t)

/-- Uncut energy for an invertible real linear chart, P2:L4146–4152.
This also serves C4 of the alternative joining proof with A = a z + b conj z. -/
def InsertionAnisotropicEnergy.Stmt : Prop :=
  ∀ (A : E2 ≃L[ℝ] E2) (t : ℝ), 0 < t →
    let q := insertionProfile (fun _ => 1) 1 t A
    ContDiff ℝ ∞ q ∧ Integrable (insertionEnergyDensity q) ∧
    insertionEnergy q =
      2 * Real.pi * (∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ ^ 2) /
        |LinearMap.det A.toLinearEquiv.toLinearMap|

/-- Uniform tail error of a cutoff, including interpolations between two radii.
P2:L3982, L4141–4152, L4508–4510. Constants are independent of D and t. -/
def InsertionCutoffEnergy.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
  ∀ (A : E2 ≃L[ℝ] E2), ‖A.toContinuousLinearMap‖ ≤ K →
    ‖A.symm.toContinuousLinearMap‖ ≤ K →
  ∀ (D t : ℝ), 1 ≤ D → 0 < t →
    let q := insertionProfile ψ (D * t) t A
    let u := insertionProfile (fun _ => 1) 1 t A
    Integrable (insertionEnergyDensity q) ∧ Integrable (insertionEnergyDensity u) ∧
    |insertionEnergy q - insertionEnergy u| ≤ C / D ^ 2

/-- The exact lower bound for a round cutoff, by the radial signed-area identity.
P2:L3982 and L4509. A phase or reflection is an orthogonal change of frame. -/
def InsertionRoundEnergy.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∃ C : ℝ, 0 < C ∧
    ∀ (D t : ℝ), 1 ≤ D → 0 < t →
      let q := insertionProfile ψ (D * t) t (ContinuousLinearEquiv.refl ℝ E2)
      Integrable (insertionEnergyDensity q) ∧
      4 * Real.pi ≤ insertionEnergy q ∧ insertionEnergy q ≤ 4 * Real.pi + C / D ^ 2

/-- P2:L4131–4135 and L4334. Tail estimates in the fixed north-pole frame. -/
def InsertionProfileTail.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
  ∀ (A : E2 ≃L[ℝ] E2), ‖A.toContinuousLinearMap‖ ≤ K →
    ‖A.symm.toContinuousLinearMap‖ ≤ K →
  ∀ (R t : ℝ), t ≤ R → 0 < t → ∀ x : E2, t ≤ ‖x‖ →
    let q := insertionProfile ψ R t A
    ‖q x - EuclideanSpace.single 2 1‖ ≤ C * t / ‖x‖ ∧
    ‖fderiv ℝ q x‖ ≤ C * t / ‖x‖ ^ 2

/-- P2:L3997, L4039–4049, L4141–4152, L4509–4514.
The profile is jointly smooth when cutoff radius, scale and linear chart all move, also at
scale zero away from the centre. It has unit length and is constant from twice the radius on. -/
def InsertionProfileFamily.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ S : Set ℝ, IsOpen S →
    ∀ (R t : ℝ → ℝ) (A : ℝ → E2 ≃L[ℝ] E2),
      ContDiffOn ℝ ∞ R S → ContDiffOn ℝ ∞ t S →
      ContDiffOn ℝ ∞ (fun s => (A s).toContinuousLinearMap) S → (∀ s ∈ S, 0 < R s) →
      ContDiffOn ℝ ∞ (fun p : ℝ × E2 => insertionProfile ψ (R p.1) (t p.1) (A p.1) p.2)
        {p | p.1 ∈ S ∧ (0 < t p.1 ∨ p.2 ≠ 0)} ∧
      ∀ s ∈ S, ∀ x : E2,
        ((0 < t s ∨ x ≠ 0) → ‖insertionProfile ψ (R s) (t s) (A s) x‖ = 1) ∧
        (2 * R s ≤ ‖x‖ →
          insertionProfile ψ (R s) (t s) (A s) x = EuclideanSpace.single 2 1)

end SigmaModel
