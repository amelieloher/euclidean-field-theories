module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Statements.Bg.Laws.CondTower
public import SigmaModel.Statements.Bg.Sphere.Uniform

/-! # u.model.anchor-nonzero (L487–L495, L8181)

The periodically wrapped weights are nonnegative and sum to one. The direction of the anchor
is uniform by the rotation invariance of the torus law.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel

/-- u.model.anchor-nonzero (L487–L495), used at L8181 and in Theorem G.
The anchor is a finite sum of spins with deterministic nonnegative weights
whose sum is one, including for wrapped cells. Smooth compact support and bounded
spins justify the integral; `IsLangevin.measurable` gives measurability of this sum
and its direction. Use `Bg.TorusDisintegration.Stmt` to condition on one spin of
positive weight and the singleton Gibbs density relative to the atomless sphere law.
The scale factor is positive on `IsRemaining`. -/
def FieldAnchorNonzero.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (h : E2 → ℝ), IsAnchorWeight h →
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), 3 ≤ R → IsRemaining n β r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
        Measurable (fun o => anchor β r B h (fun t => q t o)) ∧
        Measurable (fun o => anchorDir β r B h (fun t => q t o)) ∧
        ∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0

/-- u.model.anchor-nonzero (L487–L495), and the direction of the anchor is uniform (L8181: "uniform
by symmetry"). Use `FieldAnchorNonzero.Stmt`, `Bg.CondLawRotation.Stmt` and
`Bg.SphereUniform.Stmt`. -/
def FieldAnchorUniform.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (h : E2 → ℝ), IsAnchorWeight h →
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), 3 ≤ R → IsRemaining n β r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
        P.map (fun o => anchorDir β r B h (fun t => q t o)) = (sphUnif n).map Subtype.val

end SigmaModel
