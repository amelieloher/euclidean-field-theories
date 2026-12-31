module

public import SigmaModel.Defs.Mass.Local
public import SigmaModel.Defs.Mob.Direction

/-! l.mass.local (L6243–L6254 and L6262–L6269). -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace SigmaModel

/-- The trace estimate at one moment and one specified period. -/
def MassTraceControl (n L j R : ℕ) [NeZero R] (β p C : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ (i : ℕ), i ≤ j → ∀ o : Site R R,
    let ℓ := L ^ i
    let K := fun q => traceCost (condLaw β (square o ℓ) q) (β / (ℓ : ℝ) ^ 2)
    AEMeasurable K (torusLaw β R R n) ∧
    eLpNorm K (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C * B i / β)

/-- The trace estimate uniformly over all periods and positions at a prescribed moment. -/
def MassLocalCosts (n L mStar : ℕ) (H a C₀ : ℝ) : Prop :=
  ∀ p : ℝ, 2 ≤ p → ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R], MassGridData n L H β B j →
    B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R → MassTraceControl n L j R β p C B

/-- L6248–L6253 and L6262–L6269, at a fixed choice of the Mob mollification.
Continuity of the finite-site direction and its tangential differential gives
integrability. Lift the displacement before torus reduction for the chord estimate. -/
def MassLocalDirections {n L : ℕ} [NeZero L] (H : ℝ) (mStar : ℕ)
    (ρ : ℝ → ℝ) (smoothing a C₀ : ℝ) : Prop :=
  ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
    ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R],
      MassGridData n L H β B j → B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R →
    let ℓ := L ^ j
    let y : (MobOffset ℓ → Amb n) → Amb n := mobDirection ρ smoothing B j
    let μ := torusLaw β R R n
    let Y := fun (o : Site R R) q => y (ambient (mobCellSpins o q))
    ContDiff ℝ ∞ y ∧
    (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, y (ambient (rotConfig g q)) = g (y (ambient q))) ∧
    (∀ q : Config (MobOffset ℓ) n, ‖y (ambient q)‖ ≤ 1) ∧
    ∀ o : Site R R,
      eLpNorm (fun q => 1 - ‖Y o q‖) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C / B j) ∧
      eLpNorm (fun q => Real.sqrt (∑ a : Fin n, ∑ d : MobOffset ℓ × Fin n,
        (mobJacobian y (mobCellSpins o q) a d) ^ 2)) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C / (ℓ * Real.sqrt (B j / β))) ∧
      ∀ (k : ℕ), k ≤ h → ∀ u v : ℤ, u.natAbs + v.natAbs ≤ 4 * L ^ k →
        let o' := o + (((u * (ℓ : ℤ) : ℤ) : ZMod R), ((v * (ℓ : ℤ) : ℤ) : ZMod R))
        eLpNorm (fun q => Y o q - Y o' q) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C * Real.sqrt ((1 + k) / B j))

end SigmaModel
