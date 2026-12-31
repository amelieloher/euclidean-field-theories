module

public import SigmaModel.Defs.Loc.Geometry
public import SigmaModel.Defs.Mass.LocalBounds

/-!
# l.mass.local (L6243–L6254, L6256–L6269)

Separate geometric admission, cost, and the estimates on the already defined Mob direction.
Each moment constant is chosen before the number of scales to inspect.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace SigmaModel

/-- L6257–L6261 and L6269. Select the original period or a comparison period.
The stiffness and side bounds hold before comparing or transferring local tests. The last
clause is (e.loc.margin) at every level through `j + h + 2` (L6262), as `MobRectWindow` and the
chord estimates ask it. For a full weak side use `LocFullPeriodMargin.Stmt`. In the pressure window
take the power of two nearest to `R` and the divisor `L ^ (N - c₀)`, with the exponent `Pper + 1`
of `LocFullPeriodMargin.Stmt` at an auxiliary full weak side. -/
def MassLocalPeriod.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → IsDyadic L →
  ∀ H : ℝ, 2 ≤ H → ∀ mStar : ℕ, 1 ≤ mStar → ∀ a C₀ : ℝ, 0 < a → 0 ≤ C₀ →
  ∀ (h : ℕ), 1 ≤ h → ∀ (Pper : ℝ), 0 < Pper →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ),
      MassGridData n L H β B j → B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R →
    let i := j + h + 2
    i ≤ gridTop n L H β ∧ B j / 2 ≤ B i ∧ ((h + 2 : ℕ) : ℝ) ≤ (B i) ^ (2 / 3 : ℝ) ∧
    4 * (10 * L ^ h * L ^ j + 2) ≤ R ∧
    ∃ P : ℕ, 3 ≤ P ∧
      (P = R ∨ (IsDyadic P ∧ (R : ℝ) / Real.sqrt 2 ≤ P ∧ (P : ℝ) ≤ Real.sqrt 2 * R)) ∧
      ∀ k ≤ i, LocMargin L (gridTop n L H β) k P P (B k) Pper

/-- L6248, L6262, L6269. The conditional costs depend on the square and its
neighbours by `condLaw`. Measurability is supplied by `Bg.FibreMeasurable.Stmt`.
Apply `CostTraceRate.Stmt` at `ℓᵢ/Bᵢ` and transfer by `MassSides.Stmt`.
On a full weak side `MassLocalPeriod.Stmt` may give a period other than `R`; then
`LocFullPeriodMargin.Stmt` supplies the pressure window that `MassSides.Stmt` needs. -/
def MassLocalCost.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 2 ≤ H₀ ∧
  ∀ H ≥ H₀, ∀ mStar : ℕ, 1 ≤ mStar → ∀ a C₀ : ℝ, 0 < a → 0 ≤ C₀ →
    MassLocalCosts n L mStar H a C₀

/-- l.mass.local, L6264–L6269 before the smooth directions replace the
microscopic mean directions. Use `MassLocalPeriod.Stmt`, `MobMeanCloseness.Stmt`,
`CostAngleChord.Stmt`, `LocPrefix.Stmt`, and `LocChords.Stmt` on a common
translated prefix. The means are bounded Borel functions with the existing
zero-mean convention. The period transfer is `MassSides.Stmt`.
The strengths and the prefixes of every length come from `RegularSetupExists.Stmt` (part Drift).
On a full weak side `MassLocalPeriod.Stmt` may give a period other than `R`; then
`LocFullPeriodMargin.Stmt` supplies the pressure window that `MassSides.Stmt` needs. -/
def MassLocalMeanChord.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
  ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 2 ≤ H₀ ∧
  ∀ H ≥ H₀, ∀ (mStar : ℕ), 1 ≤ mStar → ∀ a C₀ : ℝ, 0 < a → 0 ≤ C₀ →
  ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
    ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R],
      MassGridData n L H β B j → B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R →
    let ℓ := L ^ j
    ∀ (o : Site R R) (k : ℕ), k ≤ h →
    ∀ u v : ℤ, u.natAbs + v.natAbs ≤ 4 * L ^ k →
      let o' := o + (((u * (ℓ : ℤ) : ℤ) : ZMod R), ((v * (ℓ : ℤ) : ℤ) : ZMod R))
      eLpNorm (fun q => meanDir q (square o ℓ) - meanDir q (square o' ℓ))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C * Real.sqrt ((1 + k) / B j))

/-- l.mass.local, L6243–L6269. Use `MassLocalPeriod.Stmt`, `MobDirectionSmooth.Stmt`,
`MobDirectionCloseness.Stmt`, `MobDirectionGram.Stmt`, `LocPrefix.Stmt`,
`LocRectanglePrefix.Stmt`, `MassLocalMeanChord.Stmt` and `MassSides.Stmt`.
The smoothing constant is fixed before moments and thresholds.
The strengths and the prefixes of every length come from `RegularSetupExists.Stmt` (part Drift).
On a full weak side `MassLocalPeriod.Stmt` may give a period other than `R`; then
`LocFullPeriodMargin.Stmt` supplies the pressure window that `MassSides.Stmt` needs. -/
def MassLocalDirection.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ρ : ℝ → ℝ, IsMobMollifier ρ →
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧
  ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∃ smoothing : ℝ, 0 < smoothing ∧
  ∀ (mStar : ℕ), 1 ≤ mStar → ∀ a C₀ : ℝ, 0 < a → 0 ≤ C₀ →
    MassLocalDirections (n := n) (L := L) H mStar ρ smoothing a C₀

end SigmaModel

