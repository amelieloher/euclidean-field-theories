module

public import SigmaModel.Defs.Mob.Projection
public import SigmaModel.Statements.Mob.Direction

/-!
# Estimates for the direction derivative products

p.mob.direction/ii, L5313–L5348. Split at the Gram increments and at the
derivative telescope. All factors are Borel functions of the microscopic spins,
by the zero convention and the smooth normalization.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel

noncomputable section

/-- Counting normalization of the actual derivative Gram, L5345–L5347. -/
def MobGramBlocks.Stmt : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [Nonempty ι] (t : ℝ), 0 ≤ t →
    ∀ (y : (ι → Amb n) → Amb n) (q : Config ι n),
      mobGram t y q =
        (Fintype.card ι : ℝ)⁻¹ • ∑ x,
          (mobJacobianBlock t y q x).transpose * mobJacobianBlock t y q x

/-- The projection-product estimates use one scale and normalization setup. The
telescope averages over a uniformly chosen microscopic offset independently of the spins.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobProductEstimate
    (test : ∀ (_n t w L : ℕ) [NeZero t] [NeZero w] [NeZero L], (ℝ → ℝ) → ℝ → ℝ → (ℕ → ℝ) →
      ℕ → Site t w → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ cMin > (0 : ℝ), ∀ c ≥ cMin, ∀ (ρ : ℝ → ℝ), IsMobMollifier ρ →
    ∀ p M : ℝ, 2 ≤ p → 1 ≤ M →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε → ∀ j, Bmin ≤ B j →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], MobRectWindow L s.N j t w (B j) Pper →
    ∀ a : Site t w, test n t w L ρ c β B j a p M C

/-- L5324–L5333. Uniform product moments and the summed Gram increments.
Inputs `MobProjectionStep.Stmt`, `CostAngleTensor.Stmt` and
`CostPathDyadicCount.Stmt`. Bound each partial product in the proof of the increment estimate.
Use the same moment bound starting at a selected child in `MobDerivativeTelescope.Stmt`.
The scalar average is a finite counting average. -/
def MobProjectionGram.Stmt : Prop :=
  MobProductEstimate fun n t w L [_it : NeZero t] [_iw : NeZero w] [_iL : NeZero L]
      ρ c β B j a p _ C =>
    let I := MobOffset (L ^ j)
    let μ := torusLaw β t w n
    let P := fun q x => mobProjectionProduct (L := L) ρ c B j (mobCellSpins a q) x
    (((Fintype.card I : ℝ≥0∞)⁻¹ *
      ∑ x : I, (eLpNorm (fun q : Config (Site t w) n => P q x)
        (ENNReal.ofReal p) μ) ^ p) ^ p⁻¹ ≤ ENNReal.ofReal C) ∧
    eLpNorm (fun q : Config (Site t w) n =>
      (Fintype.card I : ℝ)⁻¹ • (∑ x : I, (P q x).transpose * P q x) -
        mobProjection (meanDir q (square a (L ^ j)))) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * mobEpsilon (B j))

/-- L5335–L5342. The derivative telescope with the normalized blocks.
Inputs `MobNormalizerDerivative.Stmt`, `MobDirectionCloseness.Stmt` at high
accuracy and the projection moment bound on subintervals of the selected levels. -/
def MobDerivativeTelescope.Stmt : Prop :=
  MobProductEstimate fun n t w L [_it : NeZero t] [_iw : NeZero w] [_iL : NeZero L]
      ρ c β B j a p M C =>
    let I := MobOffset (L ^ j)
    let μ := torusLaw β t w n
    let E := fun (q : Config (Site t w) n) (x : I) =>
      mobJacobianBlock (B j / β) (mobDirection (L := L) ρ c B j) (mobCellSpins a q) x -
        mobProjectionProduct (L := L) ρ c B j (mobCellSpins a q) x
    (((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ x : I,
      (eLpNorm (fun q => E q x) (ENNReal.ofReal p) μ) ^ p) ^ p⁻¹) ≤
      ENNReal.ofReal (C * (B j) ^ (-M))

end

end SigmaModel
