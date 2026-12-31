module

public import SigmaModel.Defs.JoinCont.Annulus
public import SigmaModel.Defs.Geom.Mobius
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Determinant

/-! # C3–C4, P2:L4094–4152
The finite stereographic chart at the north pole, and the upper half-space
energy. The finite chart is used only away from that pole.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

noncomputable section

def joinNorth : Amb 3 := EuclideanSpace.single 2 1

def joinStereo (w : Amb 3) : E2 :=
  (1 - w 2)⁻¹ • WithLp.toLp 2 ![w 0, w 1]

def joinChartDomain (v : JoinContField) (r : ℝ) : Set E2 :=
  {x ∈ Metric.ball 0 r | v x ≠ joinNorth}

def JoinContRegularValue (v : JoinContField) (r : ℝ) (y : E2) : Prop :=
  ∀ x ∈ joinChartDomain v r, joinStereo (v x) = y →
    LinearMap.det (fderiv ℝ (joinStereo ∘ v) x).toLinearMap ≠ 0

def joinMobiusInterior (v : JoinContField) (r : ℝ) (p : E2 × ℝ) : JoinContField :=
  fun x => if ‖x‖ < r then halfSpaceMobius p.1 p.2 (v x) else v x

def joinMobiusEnergy (v : JoinContField) (r : ℝ) (p : E2 × ℝ) : ℝ :=
  ∫ x in joinContDisk r, insertionEnergyDensity v x *
    halfSpaceMobiusDilation p.1 p.2 (v x)

def joinHalfSpace : Set (E2 × ℝ) := {p | 0 < p.2}

def joinHyperbolicLaplace (f : E2 × ℝ → ℝ) (p : E2 × ℝ) : ℝ :=
  (∑ i : Fin 2, iteratedFDeriv ℝ 2 f p
    ![(EuclideanSpace.single i 1, 0), (EuclideanSpace.single i 1, 0)]) +
    iteratedFDeriv ℝ 2 f p ![(0, 1), (0, 1)] - fderiv ℝ f p (0, 1) / p.2

def JoinHalfSpaceHarmonic (f : E2 × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f joinHalfSpace ∧ ∀ p ∈ joinHalfSpace, joinHyperbolicLaplace f p = 0

def joinPoissonExtension (ψ : E2 → ℝ) (p : E2 × ℝ) : ℝ :=
  (∫ y : E2, ψ y * p.2 ^ 2 / (p.2 ^ 2 + ‖y - p.1‖ ^ 2) ^ 2) / Real.pi

def joinFlattenInterior (v : JoinContField) (r : ℝ) (c : Amb 3) : JoinContField :=
  fun x => if ‖x‖ < r then c else v x

/-- Exact cut linear profiles, with constant surroundings. All disks are
contained in the interior and have a buffer beyond the cutoff. -/
def JoinContLinearFamily (ψ : ℝ → ℝ) (r Q η : ℝ) (v : JoinContField)
    {m : ℕ} (z : Fin m → E2) (A : Fin m → E2 ≃L[ℝ] E2) : Prop :=
  (∀ i, Metric.closedBall (z i) (3 * Q * η) ⊆ Metric.ball 0 r) ∧
  (∀ i j, i ≠ j → Disjoint (Metric.closedBall (z i) (3 * Q * η))
    (Metric.closedBall (z j) (3 * Q * η))) ∧
  (∀ i x, x ∈ Metric.closedBall (z i) (3 * Q * η) →
    v x = insertionProfile ψ (Q * η) η (A i) (x - z i)) ∧
  ∀ x ∈ Metric.ball 0 r, (∀ i, x ∉ Metric.closedBall (z i) (3 * Q * η)) →
    v x = joinNorth

/-- Round profiles use a positive physical scale, a ratio, and an orthogonal
source frame. The family is flat in the remaining portion of the disk. -/
def JoinContRoundFamily (ψ : ℝ → ℝ) (r Dmin : ℝ) (v : JoinContField)
    {m : ℕ} (z : Fin m → E2) (t D : Fin m → ℝ)
    (O : Fin m → E2 ≃ₗᵢ[ℝ] E2) : Prop :=
  (∀ i, 0 < t i ∧ 1 ≤ D i ∧ Dmin ≤ D i ∧
    Metric.closedBall (z i) (3 * D i * t i) ⊆ Metric.ball 0 r) ∧
  (∀ i j, i ≠ j → Disjoint (Metric.closedBall (z i) (3 * D i * t i))
    (Metric.closedBall (z j) (3 * D j * t j))) ∧
  (∀ i x, x ∈ Metric.closedBall (z i) (3 * D i * t i) →
    v x = insertionProfile ψ (D i * t i) (t i) (O i).toContinuousLinearEquiv (x - z i)) ∧
  ∀ x ∈ Metric.ball 0 r, (∀ i, x ∉ Metric.closedBall (z i) (3 * D i * t i)) →
    v x = joinNorth

end
end SigmaModel

