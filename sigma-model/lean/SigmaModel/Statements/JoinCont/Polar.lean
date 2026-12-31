module

public import SigmaModel.Defs.JoinCont.Annulus

/-! # C1 and log cutoff (C2), P2:L4158–4219 -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

/-- Bounded local energy gives the disk bound by a unit-disk cover. -/
def JoinContDiskBound.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ R G : ℝ, 1 ≤ R → 1 ≤ G →
    ∀ v : JoinContField, JoinContRegular R v → JoinContDensityBound R G v →
    ∀ b : ℝ, 1 ≤ b → b ≤ R →
      joinContEnergy v (joinContDisk b) ≤ C * G * b ^ 2

/-- Conformal log-polar energy identity, no chart read at the origin. -/
def JoinContPolarEnergy.Stmt : Prop :=
  ∀ R ρ₀ ρ₁ : ℝ, ρ₀ ≤ ρ₁ → Real.exp ρ₁ ≤ R →
    ∀ v : JoinContField, JoinContRegular R v →
    joinContEnergy v (joinContAnnulus (Real.exp ρ₀) (Real.exp ρ₁)) =
      (∫ ρ in ρ₀..ρ₁, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖joinRadialDeriv v ρ θ‖ ^ 2 + ‖joinAngularDeriv v ρ θ‖ ^ 2) / 2

/-- C1. The middle half leaves room for the strip of width 8s. -/
def JoinContCircle.Stmt : Prop :=
  ∀ R r B s : ℝ, 0 < r → Real.exp 1 * r ≤ R → 1 ≤ B →
    0 < s → s < 1 / 16 →
    ∀ v : JoinContField, JoinContRegular R v →
    joinContEnergy v (joinContAnnulus r (Real.exp 1 * r)) ≤ B →
    ∃ ρ ∈ Set.Icc (Real.log r + 1 / 4) (Real.log r + 3 / 4),
      joinTraceEnergy v ρ ≤ 16 * B ∧
      joinContEnergy v (joinContBand ρ s) ≤ 64 * s * B

/-- C2 smooth logarithmic ramps, with fixed positive margins and the time
weight shared with L1. The estimate also holds during the rounded portions. -/
def JoinContLogCutoff.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a r : ℝ, 1 ≤ a → Real.exp 1 * a ≤ r →
    ∃ χ : E2 → ℝ, JoinContCutoff a r (2 * Real.exp 1 * r ^ 2 / a) χ ∧
    ∀ T : ℝ, 0 ≤ T →
      Integrable (fun x : E2 => ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) T) ∧
      (∫ x : E2, ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) T) ≤
        C * Real.sqrt T / Real.log (r / a)

end SigmaModel
