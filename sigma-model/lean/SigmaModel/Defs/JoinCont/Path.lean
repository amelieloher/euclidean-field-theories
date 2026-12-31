module

public import SigmaModel.Defs.Geom.Profile

/-!
# l.del.join, Statement C (C1–C5), P2:L4070–4089, L4500–4519

Local ambient C² maps, with a unit buffer for local disk energies. Continuous pieces
have jointly continuous spatial first derivatives and uniform Lipschitz time speed.
The jump disk has constant surroundings and a strictly positive scale.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

noncomputable section

abbrev JoinContField := E2 → Amb 3

def joinContEnergy (v : JoinContField) (S : Set E2) : ℝ :=
  ∫ x in S, insertionEnergyDensity v x

def joinContDisk (r : ℝ) : Set E2 := Metric.closedBall 0 r

def joinContRegion (R : ℝ) : Set E2 := Metric.ball 0 (R + 2)

/-- Values outside the buffered disk are immaterial; no finite total energy is assumed. -/
def JoinContRegular (R : ℝ) (v : JoinContField) : Prop :=
  ContDiffOn ℝ 2 v (joinContRegion R) ∧
  ∀ x ∈ joinContRegion R, ‖v x‖ = 1

def JoinContDensityBound (R G : ℝ) (v : JoinContField) : Prop :=
  ∀ z ∈ joinContDisk R, joinContEnergy v (Metric.closedBall z 1) ≤ G

/-- The common exterior is fixed even outside the region of regularity. -/
def JoinContHomotopy (R : ℝ) (S : Set E2) (H : ℝ)
    (v w : JoinContField) (p : ℝ → JoinContField) : Prop :=
  p 0 = v ∧ p 1 = w ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, JoinContRegular R (p t) ∧
    Set.EqOn (p t) v Sᶜ ∧ joinContEnergy (p t) (joinContDisk R) ≤ H) ∧
  ContinuousOn (fun tx : ℝ × E2 => p tx.1 tx.2)
    (Set.Icc 0 1 ×ˢ joinContRegion R) ∧
  ContinuousOn (fun tx : ℝ × E2 => fderiv ℝ (p tx.1) tx.2)
    (Set.Icc 0 1 ×ˢ joinContRegion R) ∧
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∀ x ∈ joinContRegion R, ‖p s x - p t x‖ ≤ K * |s - t|

/-- Flat to round jump. The radius 3Dt leaves a margin beyond the profile support 2Dt.
The orthogonal source frame allows either sign and every phase.
The last clause, that the energy rises by at least `4π` on the disk of radius `R`, is an addition
to the text of l.del.join (P2:L4076–4080); the paper uses the bound at P2:L4509. -/
def JoinContInsertion (ψ : ℝ → ℝ) (Dmin R : ℝ) (S : Set E2)
    (flat round : JoinContField) : Prop :=
  ∃ (z : E2) (t D : ℝ) (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3),
    0 < t ∧ Dmin ≤ D ∧ 1 ≤ D ∧
    Metric.closedBall z (3 * D * t) ⊆ S ∧ S ⊆ Metric.ball 0 R ∧
    (∀ x ∈ Metric.closedBall z (3 * D * t),
      flat x = O (EuclideanSpace.single 2 1) ∧
      round x = O (insertionProfile ψ (D * t) t A.toContinuousLinearEquiv (x - z))) ∧
    Set.EqOn flat round (Metric.closedBall z (3 * D * t))ᶜ ∧
    joinContEnergy flat (joinContDisk R) + 4 * Real.pi ≤
      joinContEnergy round (joinContDisk R)

/-- Finite concatenation, graded by the number of jumps. Both endpoints of each
jump are included in the energy cap. Continuous pieces can have distinct speeds. -/
inductive JoinContChain (ψ : ℝ → ℝ) (Dmin R : ℝ) (S : Set E2) (H : ℝ) :
    ℕ → JoinContField → JoinContField → Prop
  | refl {v} (regular : JoinContRegular R v)
      (height : joinContEnergy v (joinContDisk R) ≤ H) :
      JoinContChain ψ Dmin R S H 0 v v
  | hom {v w} (p : ℝ → JoinContField)
      (path : JoinContHomotopy R S H v w p) :
      JoinContChain ψ Dmin R S H 0 v w
  | jump {v w} (hv : JoinContRegular R v) (hw : JoinContRegular R w)
      (ev : joinContEnergy v (joinContDisk R) ≤ H)
      (ew : joinContEnergy w (joinContDisk R) ≤ H)
      (profile : JoinContInsertion ψ Dmin R S v w ∨ JoinContInsertion ψ Dmin R S w v) :
      JoinContChain ψ Dmin R S H 1 v w
  | trans {v w u m n}
      (first : JoinContChain ψ Dmin R S H m v w)
      (second : JoinContChain ψ Dmin R S H n w u) :
      JoinContChain ψ Dmin R S H (m + n) v u

end
end SigmaModel
