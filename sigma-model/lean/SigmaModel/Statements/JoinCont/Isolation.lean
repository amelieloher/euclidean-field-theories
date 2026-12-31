module

public import SigmaModel.Defs.JoinCont.Interior
public import SigmaModel.Statements.Geom.Profile

/-! # C4, P2:L4129–4152, L4509–4514
Uniform inverse bounds, cutoff in reciprocal coordinates, real linear rounding,
then deletion of the resulting round profiles. Q is a scaled spatial radius,
distinct from the final ratio D = Q times the larger linear coefficient.
-/

@[expose] public section

open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- C4 quantitative inverse bounds over a compact regular-value set. -/
def JoinContInverseBounds.Stmt : Prop :=
  ∀ R r : ℝ, 0 < r → r < R → ∀ v : JoinContField, JoinContRegular R v →
    (∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth) →
    ∀ K : Set E2, IsCompact K → (∀ y ∈ K, JoinContRegularValue v r y) →
    ∃ (M : ℕ) (ρ d C : ℝ), 0 < ρ ∧ 0 < d ∧ 1 ≤ C ∧
    ∀ y ∈ K, ∃ roots : Finset E2, roots.card ≤ M ∧
      (∀ x, x ∈ roots ↔ x ∈ joinChartDomain v r ∧ joinStereo (v x) = y) ∧
      (∀ z ∈ roots, Metric.closedBall z (4 * ρ) ⊆ joinChartDomain v r ∧
        (∀ x ∈ Metric.closedBall z (4 * ρ),
          ‖fderiv ℝ (joinStereo ∘ v) x‖ ≤ C ∧
          ‖iteratedFDeriv ℝ 2 (joinStereo ∘ v) x‖ ≤ C ∧
          ∀ h : E2, ‖h‖ / C ≤ ‖fderiv ℝ (joinStereo ∘ v) x h‖) ∧
        ∀ x ∈ Metric.closedBall z ρ,
          ‖x - z‖ / C ≤ ‖joinStereo (v x) - y‖) ∧
      (∀ z ∈ roots, ∀ z' ∈ roots, z ≠ z' → 4 * ρ ≤ dist z z') ∧
      ∀ x ∈ joinChartDomain v r, (∀ z ∈ roots, ρ ≤ dist x z) →
        d ≤ ‖joinStereo (v x) - y‖

/-- Cut the reciprocal tails and interpolate the finite charts to their linear
parts. The radius Q is chosen before η, uniformly for all y in K. -/
def JoinContCutLinear.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ R r α : ℝ, 0 < r → r < R → 0 < α →
    ∀ v : JoinContField, JoinContRegular R v →
    (∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth) →
    ∀ K : Set E2, IsCompact K → (∀ y ∈ K, JoinContRegularValue v r y) →
    ∃ (M : ℕ) (C Q₀ : ℝ), 1 ≤ C ∧ 1 ≤ Q₀ ∧
    ∀ Q : ℝ, Q₀ ≤ Q → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ y ∈ K,
      ∃ (m : ℕ) (z : Fin m → E2) (A : Fin m → E2 ≃L[ℝ] E2)
        (w : JoinContField) (p : ℝ → JoinContField),
      m ≤ M ∧ (∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C ∧
        ‖(A i).symm.toContinuousLinearMap‖ ≤ C) ∧
      JoinContLinearFamily ψ r Q η w z A ∧
      JoinContHomotopy R (Metric.ball 0 r)
        (joinContEnergy (joinMobiusInterior v r (y, η)) (joinContDisk R) + α)
        (joinMobiusInterior v r (y, η)) w p

/-- C4 linear deformation: reduce the smaller complex coefficient to zero.
The uncut energy decreases and the two cut tails cost at most C m/Q². -/
def JoinContRoundLinear.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ K : ℝ, 1 ≤ K →
    ∃ C : ℝ, 0 < C ∧
    ∀ R r Q η : ℝ, 0 < r → r < R → K ≤ Q → 0 < η →
    ∀ (m : ℕ) (z : Fin m → E2) (A : Fin m → E2 ≃L[ℝ] E2),
    (∀ i, ‖(A i).toContinuousLinearMap‖ ≤ K ∧ ‖(A i).symm.toContinuousLinearMap‖ ≤ K) →
    ∀ v : JoinContField, JoinContRegular R v → JoinContLinearFamily ψ r Q η v z A →
    ∃ (w : JoinContField) (t D : Fin m → ℝ) (O : Fin m → E2 ≃ₗᵢ[ℝ] E2)
        (p : ℝ → JoinContField),
      (∀ i, D i * t i = Q * η) ∧ JoinContRoundFamily ψ r (Q / K) w z t D O ∧
      JoinContHomotopy R (Metric.ball 0 r)
        (joinContEnergy v (joinContDisk R) + C * m / Q ^ 2) v w p

/-- C4 deletion (P2:L4152–4154, L4509). Delete the first disk and retain the
other round profiles. Both the jump and its energy gain on the interior are recorded. -/
def JoinContDeleteOne.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ R r Dmin : ℝ, 0 < r → r < R → 1 ≤ Dmin →
    ∀ (m : ℕ) (z : Fin (m + 1) → E2) (t D : Fin (m + 1) → ℝ)
      (O : Fin (m + 1) → E2 ≃ₗᵢ[ℝ] E2) (v : JoinContField), JoinContRegular R v →
      JoinContRoundFamily ψ r Dmin v z t D O →
      ∃ w : JoinContField, JoinContRegular R w ∧
        JoinContInsertion ψ Dmin R (Metric.ball 0 r) w v ∧
        JoinContRoundFamily ψ r Dmin w (fun i => z i.succ) (fun i => t i.succ)
          (fun i => D i.succ) (fun i => O i.succ) ∧
        joinContEnergy w (joinContDisk r) + 4 * Real.pi ≤ joinContEnergy v (joinContDisk r) ∧
        joinFlattenInterior w r joinNorth = joinFlattenInterior v r joinNorth

/-- Each disk saves at least 4π, by InsertionRoundEnergy, and the other disks
are unchanged. Empty families give a constant path with zero jumps. -/
def JoinContDeleteFamily.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ R r Dmin : ℝ, 0 < r → r < R → 1 ≤ Dmin →
    ∀ (m : ℕ) (z : Fin m → E2) (t D : Fin m → ℝ) (O : Fin m → E2 ≃ₗᵢ[ℝ] E2)
      (v : JoinContField), JoinContRegular R v → JoinContRoundFamily ψ r Dmin v z t D O →
      JoinContChain ψ Dmin R (Metric.ball 0 r) (joinContEnergy v (joinContDisk R))
        m v (joinFlattenInterior v r joinNorth) ∧
      4 * Real.pi * m ≤ joinContEnergy v (joinContDisk r)

/-- C3–C4 interior contraction, in the original target frame. Count is bounded
by energy before deletion; no uniform derivative or minimum jump scale is needed here. -/
def JoinContContract.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ R r α Dmin : ℝ, 0 < r → r < R → 0 < α → 1 ≤ Dmin →
    ∀ (v : JoinContField) (c : Sph 3), JoinContRegular R v → JoinContCollar v r c →
    ∃ n : ℕ, JoinContChain ψ Dmin R (Metric.ball 0 r)
      (joinContEnergy v (joinContDisk R) + α) n v (joinFlattenInterior v r c) ∧
      4 * Real.pi * n ≤ joinContEnergy v (joinContDisk R) + α

end
end SigmaModel
