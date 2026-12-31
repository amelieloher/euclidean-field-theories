module

public import SigmaModel.Defs.Mob.Residual
public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Statements.Cost.Trace

/-!
# The cost matrix and its residual

e.mob.matrix (L5373–L5377), p.mob.residual (L5353–L5361, proof L5363–L5379),
and the torus clause of Theorem C (L396–L404, L5381–L5406).
the corrected statement. Norms under the conditional law and all outside moments use
the literal laws of the model.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal Matrix.Norms.L2Operator

namespace SigmaModel

noncomputable section

/-- The direction and Gram bounds consumed by the conditional cost argument, L5364–L5372.
The scale is any real `δ ≥ 0`, and the argument (Ae') will be exterior. -/
def MobCostDirectionBounds {R n L : ℕ} [NeZero R] [NeZero L] (ρ : ℝ → ℝ)
    (c β : ℝ) (B : ℕ → ℝ) (j : ℕ) (a : Site R R) (p δ : ℝ) : Prop :=
  let μ := torusLaw β R R n
  let s := L ^ j
  ContDiff ℝ ∞ (mobDirection (n := n) (L := L) ρ c B j) ∧
  (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (MobOffset s) n),
    mobDirection (L := L) ρ c B j (ambient (rotConfig g q)) =
      g (mobDirection (L := L) ρ c B j (ambient q))) ∧
  eLpNorm (fun q => mobDirection (L := L) ρ c B j (ambient (mobCellSpins a q)) -
    mobRightDir a s q) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal δ ∧
  eLpNorm (fun q => mobGram (B j / β) (mobDirection (L := L) ρ c B j) (mobCellSpins a q) -
    mobProjection (mobRightDir a s q)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal δ

/-- An exterior-measurable finite trace envelope, with the same conventions as `TraceBound`.
The exterior condition is preserved in `MobMatrix.Stmt`; `Bg.FibreMeasurable.Stmt`
or conditional integration replaces a full-configuration envelope by one of the exterior. -/
def MobTraceEnvelope {R n : ℕ} [NeZero R] (β B : ℝ) (a : Site R R) (s : ℕ)
    (h p δ : ℝ) : Prop :=
  MobExteriorBound (n := n) β (square a s) p δ fun η E =>
    traceCost (condLaw β (square a s) η) (β / h ^ 2) /
      (((n : ℝ) - 1) * (B / β)) - 1 ≤ E

/-- e.mob.matrix, L5373–L5377. Inputs `MobCostDirectionBounds`, `CostTraceRate.Stmt`,
`FormCalc.CostForms.Stmt`, `RotCostQuadratic.Stmt` and `MeanSpinNonzero.Stmt`.
The adjacent cell is disjoint from the square by `SquareGeometry.Stmt`.
Measurability comes from conditional Jensen and the exterior trace envelope.
Zero penalty is included, using the infimum. -/
def MobMatrix.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R L : ℕ) [NeZero R] [NeZero L], 3 ≤ R → ∀ (j : ℕ), 2 * L ^ j ≤ R →
    ∀ (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ) (a : Site R R) (h p δ : ℝ),
      0 < β → 0 < B j → 0 < h → 2 ≤ p → 0 ≤ δ →
      MobCostDirectionBounds (n := n) (L := L) ρ c β B j a p δ →
      MobTraceEnvelope (n := n) β (B j) a (L ^ j) h p δ →
      MobExteriorBound (n := n) β (square a (L ^ j)) p (C * δ) fun η E =>
        ∀ w : ℝ, 0 ≤ w → w ≤ β / h ^ 2 → ∀ A : Matrix (Fin n) (Fin n) ℝ,
          A.transpose = -A →
          |squareCost β η a (L ^ j) w A / (B j / β) -
            ‖Matrix.toEuclideanLin A (mobRightDir a (L ^ j) η)‖ ^ 2| ≤ E * soNormSq A

/-- p.mob.residual, L5355–L5361, L5363–L5379. Uses `MobMatrix.Stmt`, the conditional
gradient trial and the residual identity. At infinity the residual projects onto the orthogonal
complement of the closed adjoint range, with zero penalty. The exterior majorant works for
all A and h simultaneously and has a finite moment. -/
def MobResidual.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R L : ℕ) [NeZero R] [NeZero L], 3 ≤ R → ∀ (j : ℕ), 2 * L ^ j ≤ R →
    ∀ (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ) (a : Site R R) (h₀ p δ : ℝ),
      0 < β → 0 < B j → 0 < h₀ → 2 ≤ p → 0 ≤ δ →
      MobCostDirectionBounds (n := n) (L := L) ρ c β B j a p δ →
      MobTraceEnvelope (n := n) β (B j) a (L ^ j) h₀ p δ →
      let Q := square a (L ^ j)
      MobExteriorBound (n := n) β Q p (C * δ) fun η E =>
        ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → soNormSq A ≤ 1 →
        ∀ h : Option ℝ, (∀ r, h = some r → h₀ ≤ r) →
          let Y := mobResidualPair β Q η A h
          (‖Y.fst - mobResidualTrial (L := L) ρ c B β j a η A‖ ^ 2 + ‖Y.snd‖ ^ 2) /
            (B j / β * Q.card) ≤ E

/-- The full weak-period conclusions for Theorem C, L396–L404 and L5355–L5406.
Inputs `RegularSetupExists.Stmt`, `CostTraceRate.Stmt`, `MobDirectionSmooth.Stmt`,
`MobDirectionCloseness.Stmt`,
`MobDirectionGram.Stmt`, `MobMatrix.Stmt`, `FormCalc.CostSub.Stmt`,
`FormCalc.CostTorus.Stmt`, and `LocFullPeriodMargin.Stmt`.
The exterior envelope and the stated forms encode the measurability and domains. -/
def MobCostWeakPeriod.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsDyadic L →
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ mStar : ℕ, m₀ ≤ mStar →
    ∀ p p₀ : ℝ, 2 ≤ p → 1 ≤ p₀ →
    ∃ C B₀ : ℝ, 0 ≤ C ∧ 1 ≤ B₀ ∧
    ∀ β : ℝ, H ≤ β → ∀ j ≤ gridTop n L H β, ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
    B₀ ≤ B → ∀ (R : ℕ) [NeZero R], IsFullWeakPeriod n L mStar H β R →
    (∀ a : Site R R, MatrixBound (n := n) β B a (L ^ j)
      ((L : ℝ) ^ j * B ^ (-p₀)) p (C * mobEpsilon B)) ∧
    ∀ r : ℝ, (L : ℝ) ^ j ≤ r → r < L * (L : ℝ) ^ j →
      |(∑ q ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β)
        (rotField (planeGen q.1 q.2))) / (((n : ℝ) - 1) * (R : ℝ) ^ 2) - B / β| ≤
          C * mobEpsilon B * (B / β)

end

end SigmaModel
