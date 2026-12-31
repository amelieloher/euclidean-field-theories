module

public import SigmaModel.Defs.JoinCont.Interior
public import SigmaModel.Statements.JoinCont.Ring
public import SigmaModel.Statements.Geom.Mobius

/-! # C3, P2:L4094–4127
Properness and Sard, the half-space maximum principle, and escape to a
compact family of regular finite chart values. Empty preimage sets are allowed.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

/-- The pole collar makes finite compact preimages compact in the interior.
Equal dimensional Sard is applied only on the open finite chart domain. -/
def JoinContSard.Stmt : Prop :=
  ∀ R r : ℝ, 0 < r → r < R → ∀ v : JoinContField, JoinContRegular R v →
    (∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth) →
    (∀ K : Set E2, IsCompact K →
      IsCompact (joinChartDomain v r ∩ (joinStereo ∘ v) ⁻¹' K)) ∧
    IsClosed {y | ¬ JoinContRegularValue v r y} ∧
    volume {y | ¬ JoinContRegularValue v r y} = 0

/-- C3 energy equation. Parameter differentiation on compact subsets of
the positive half-space uses the smooth positive rational denominator. -/
def JoinContMobiusEnergy.Stmt : Prop :=
  ∀ R r : ℝ, 0 < r → r < R → ∀ v : JoinContField, JoinContRegular R v →
    (∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth) →
    JoinHalfSpaceHarmonic (joinMobiusEnergy v r) ∧
    joinMobiusEnergy v r (0, 1) = joinContEnergy v (joinContDisk r) ∧
    ∀ p ∈ joinHalfSpace, JoinContRegular R (joinMobiusInterior v r p) ∧
      0 ≤ joinMobiusEnergy v r p ∧
      joinContEnergy (joinMobiusInterior v r p) (joinContDisk R) =
        joinContEnergy v (joinContDisk R) - joinContEnergy v (joinContDisk r) +
          joinMobiusEnergy v r p

/-- The scalar test for C3, supported away from the closed null critical image. -/
def JoinContPoissonTest.Stmt : Prop :=
  ∀ Z : Set E2, IsClosed Z → volume Z = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ ψ : E2 → ℝ, ContDiff ℝ ∞ ψ ∧ IsCompact (tsupport ψ) ∧ tsupport ψ ⊆ Zᶜ ∧
      (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) ∧
      JoinHalfSpaceHarmonic (joinPoissonExtension ψ) ∧
      1 - ε ≤ joinPoissonExtension ψ (0, 1) ∧
      (∀ p ∈ joinHalfSpace, joinPoissonExtension ψ p ∈ Set.Icc (0 : ℝ) 1)

/-- Weak maximum principle on a bounded open set away from η=0.
Perturb by ε‖y‖², whose hyperbolic Laplacian equals 4ε. -/
def JoinContHalfSpaceMaximum.Stmt : Prop :=
  ∀ (U : E2 × ℝ → ℝ) (Ω : Set (E2 × ℝ)), JoinHalfSpaceHarmonic U →
    IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ joinHalfSpace →
    ∀ p ∈ Ω, ∃ q ∈ frontier Ω, U p ≤ U q

/-- C3 escape (P2:L4111–4125). The compactly supported Poisson test decays
on large hemispheres and at small heights away from its support. -/
def JoinContPoissonDecay.Stmt : Prop :=
  ∀ ψ : E2 → ℝ, Continuous ψ → IsCompact (tsupport ψ) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
    ∀ δ : ℝ, 0 < δ →
    (∃ R₁ : ℝ, 0 < R₁ ∧ ∀ p ∈ joinHalfSpace, R₁ ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 →
      joinPoissonExtension ψ p ≤ δ) ∧
    ∀ d : ℝ, 0 < d → ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ p ∈ joinHalfSpace, p.2 ≤ η₁ →
      (∀ y ∈ tsupport ψ, d ≤ ‖p.1 - y‖) → joinPoissonExtension ψ p ≤ δ

/-- C3 maximum principle on the sublevel component truncated by a hemisphere.
The path can be polygonal; the compact set is independent of the bottom height. -/
def JoinContHalfSpaceEscape.Stmt : Prop :=
  ∀ (U : E2 × ℝ → ℝ) (Z : Set E2), JoinHalfSpaceHarmonic U →
    (∀ p ∈ joinHalfSpace, 0 ≤ U p) → IsClosed Z → volume Z = 0 →
    ∀ α : ℝ, 0 < α →
    ∃ (K : Set E2) (η₁ : ℝ), IsCompact K ∧ K ⊆ Zᶜ ∧ 0 < η₁ ∧ η₁ < 1 ∧
    ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∃ (y : E2) (p : ℝ → E2 × ℝ) (L : ℝ), y ∈ K ∧ 0 ≤ L ∧
        p 0 = (0, 1) ∧ p 1 = (y, η) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ joinHalfSpace ∧ U (p t) < U (0, 1) + α) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          dist (p s) (p t) ≤ L * |s - t|) ∧
        U (y, η) ≤ U (0, 1) + α / 2

/-- C3 in map form. All choices through K and η₁ may depend on the interior
map, and η can subsequently be chosen as small as C4 requires. -/
def JoinContInteriorEscape.Stmt : Prop :=
  ∀ R r α : ℝ, 0 < r → r < R → 0 < α →
    ∀ v : JoinContField, JoinContRegular R v →
    (∃ d : ℝ, 0 < d ∧ ∀ x, |‖x‖ - r| < d → v x = joinNorth) →
    ∃ (K : Set E2) (η₁ : ℝ), IsCompact K ∧
      (∀ y ∈ K, JoinContRegularValue v r y) ∧ 0 < η₁ ∧ η₁ < 1 ∧
    ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∃ y ∈ K, ∃ p, JoinContHomotopy R (Metric.ball 0 r)
      (joinContEnergy v (joinContDisk R) + α) v (joinMobiusInterior v r (y, η)) p ∧
      joinContEnergy (joinMobiusInterior v r (y, η)) (joinContDisk R) ≤
        joinContEnergy v (joinContDisk R) + α / 2

end SigmaModel
