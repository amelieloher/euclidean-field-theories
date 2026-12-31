module

public import SigmaModel.Statements.JoinCont.Isolation
public import SigmaModel.Defs.JoinCont.Cut

/-! # C4 cutoff/linearization, P2:L4129–4152
The reciprocal multiplier extends to zero away from the south pole.
At a preimage of y, the multiplier remains one throughout the cut.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

noncomputable section

/-- C4 tail cut, P2:L4131–4144. Bound the cut energy density in the reciprocal chart. -/
def JoinContReciprocalDensity.Stmt : Prop :=
  ∀ (q : JoinContField) (l : E2 → ℝ) (x : E2), DifferentiableAt ℝ q x → DifferentiableAt ℝ l x →
    (∀ᶠ z in nhds x, ‖q z‖ = 1) → 0 < 1 + q x 2 →
    insertionEnergyDensity (fun z => halfSpaceMobius 0 (l z) (q z)) x ≤
      4 * ‖fderiv ℝ (fun z => l z • joinReciprocal (q z)) x‖ ^ 2

/-- C4 tail cut, P2:L4131–4135. Uniform reciprocal decay off the finite preimages. -/
def JoinContTailDecay.Stmt : Prop :=
  ∀ R r : ℝ, 0 < r → r < R → ∀ v : JoinContField, JoinContRegular R v →
    (∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth) →
    ∀ K : Set E2, IsCompact K → (∀ y ∈ K, JoinContRegularValue v r y) →
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ roots : Finset E2,
      (∀ x, x ∈ roots ↔ x ∈ joinChartDomain v r ∧ joinStereo (v x) = y) →
      ∀ η : ℝ, 0 < η → ∀ x ∈ Metric.ball (0 : E2) r, x ∉ roots →
      let q := fun z => halfSpaceMobius y η (v z)
      0 < 1 + q x 2 ∧ ‖joinReciprocal (q x)‖ ≤ C * η * (1 + ∑ z ∈ roots, ‖x - z‖⁻¹) ∧
        ‖fderiv ℝ (fun z => joinReciprocal (q z)) x‖ ≤
          C * η * (1 + ∑ z ∈ roots, (‖x - z‖ ^ 2)⁻¹)

/-- C4 tail integral, P2:L4141–4144. Translation and polar integration. -/
def JoinContInversePowerTail.Stmt : Prop :=
  ∀ (z : E2) (a : ℝ), 0 < a →
    IntegrableOn (fun x : E2 => (‖x - z‖ ^ 4)⁻¹) {x | a ≤ ‖x - z‖} ∧
    (∫ x in {x : E2 | a ≤ ‖x - z‖}, (‖x - z‖ ^ 4)⁻¹) = Real.pi / a ^ 2

/-- Uniform reciprocal tail cut, before linearization on the disks.
The O(Q⁻² + η²) error includes the region with no preimages. -/
def JoinContCutTail.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ R r : ℝ, 0 < r → r < R →
    ∀ v : JoinContField, JoinContRegular R v →
    (∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth) →
    ∀ K : Set E2, IsCompact K → (∀ y ∈ K, JoinContRegularValue v r y) →
    ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ y ∈ K,
      ∃ roots : Finset E2, roots.card ≤ M ∧ JoinContRootDisks v r y η Q roots ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E2) r,
        0 < halfSpaceMobiusDenom 0 (1 - t + t * joinCutMultiplier ψ Q η roots x)
          (halfSpaceMobius y η (v x))) ∧
      JoinContHomotopy R (Metric.ball 0 r)
        (joinContEnergy (joinMobiusInterior v r (y, η)) (joinContDisk R) +
          C * (1 / Q ^ 2 + η ^ 2))
        (joinMobiusInterior v r (y, η)) (joinCutInterior ψ v r y η Q roots 1)
        (joinCutInterior ψ v r y η Q roots)

/-- C4 linearization, P2:L4137–4141. The cut field uses the reflected finite chart. -/
def JoinContCutChart.Stmt : Prop :=
  ∀ (w : Sph 3) (y : E2) (η l : ℝ), 0 < η → (w : Amb 3) 2 ≠ 1 →
    (l ≠ 0 ∨ joinStereo w ≠ y) →
    halfSpaceMobius 0 l (halfSpaceMobius y η w) =
      joinChartProfile l (joinConj (η⁻¹ • (joinStereo w - y)))

/-- C4 linearization, P2:L4129, L4137–4141. One rescaled disk, with C¹
control on the finite chart and no singularity on the reciprocal annulus. -/
def JoinContNearLinear.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ C Q ε : ℝ, 1 ≤ C → 1 ≤ Q → 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : E2 ≃L[ℝ] E2, ‖A.toContinuousLinearMap‖ ≤ C →
      ‖A.symm.toContinuousLinearMap‖ ≤ C →
    ∀ g : E2 → E2, ContDiffOn ℝ 2 g (Metric.ball 0 (4 * Q)) →
      (∀ ξ ∈ Metric.closedBall (0 : E2) (3 * Q), ‖g ξ - A ξ‖ ≤ δ * ‖ξ‖ ∧
        ‖fderiv ℝ g ξ - A.toContinuousLinearMap‖ ≤ δ) →
      let p := fun (t : ℝ) (ξ : E2) =>
        joinChartProfile (ψ (‖ξ‖ / Q)) ((1 - t) • g ξ + t • A ξ)
      ContDiffOn ℝ 2 (fun q : ℝ × E2 => p q.1 q.2)
        (Set.Ioo (-1) 2 ×ˢ Metric.ball 0 (3 * Q)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∀ ξ ∈ Metric.closedBall (0 : E2) (3 * Q), ‖p t ξ‖ = 1 ∧
          (2 * Q ≤ ‖ξ‖ → p t ξ = joinNorth)) ∧
        |joinContEnergy (p t) (Metric.closedBall 0 (3 * Q)) -
          joinContEnergy (p 0) (Metric.closedBall 0 (3 * Q))| ≤ ε

/-- C4 on the finite chart cores and reciprocal annuli after cutting.
For fixed Q the C¹ error in the scaled coordinates tends uniformly to zero.
The parameter ε is chosen before η, with the norm bound K independent of Q, ε. -/
def JoinContReplaceLinear.Stmt : Prop :=
  ∀ ψ, InsertionCutoff ψ → ∀ R r : ℝ, 0 < r → r < R →
    ∀ v : JoinContField, JoinContRegular R v →
    (∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth) →
    ∀ K : Set E2, IsCompact K → (∀ y ∈ K, JoinContRegularValue v r y) →
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ Q ε : ℝ, 1 ≤ Q → 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ y ∈ K, ∀ roots : Finset E2,
      JoinContRootDisks v r y η Q roots →
      ∃ (z : Fin roots.card → E2) (A : Fin roots.card → E2 ≃L[ℝ] E2)
        (w : JoinContField) (p : ℝ → JoinContField),
      Function.Injective z ∧ (∀ x, x ∈ roots ↔ ∃ i, z i = x) ∧
      (∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C ∧
        ‖(A i).symm.toContinuousLinearMap‖ ≤ C) ∧
      JoinContLinearFamily ψ r Q η w z A ∧
      JoinContHomotopy R (Metric.ball 0 r)
        (joinContEnergy (joinCutInterior ψ v r y η Q roots 1) (joinContDisk R) + ε)
        (joinCutInterior ψ v r y η Q roots 1) w p

/-- C4 rounding (P2:L4146–4152). Reduce the smaller complex coefficient with a smooth
transition on the whole real line. The two operator norm bounds persist, and Geom's
moving-profile statement applies on an open time domain. -/
def JoinContLinearRounding.Stmt : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ A : E2 ≃L[ℝ] E2,
    ‖A.toContinuousLinearMap‖ ≤ K → ‖A.symm.toContinuousLinearMap‖ ≤ K →
    Integrable (insertionEnergyDensity (insertionProfile (fun _ => 1) 1 1 A)) ∧
    ∃ (k : ℝ) (O : E2 ≃ₗᵢ[ℝ] E2) (B : ℝ → E2 ≃L[ℝ] E2),
      1 / K ≤ k ∧ k ≤ K ∧ B 0 = A ∧
      (B 1).toContinuousLinearMap = k • O.toContinuousLinearEquiv.toContinuousLinearMap ∧
      ContDiff ℝ ∞ (fun t => (B t).toContinuousLinearMap) ∧
      ∀ t : ℝ, ‖(B t).toContinuousLinearMap‖ ≤ K ∧
        ‖(B t).symm.toContinuousLinearMap‖ ≤ K ∧
        Integrable (insertionEnergyDensity (insertionProfile (fun _ => 1) 1 1 (B t))) ∧
        insertionEnergy (insertionProfile (fun _ => 1) 1 1 (B t)) ≤
          insertionEnergy (insertionProfile (fun _ => 1) 1 1 A)

end
end SigmaModel
