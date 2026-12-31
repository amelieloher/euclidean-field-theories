module

public import SigmaModel.Defs.Drift.Setup
public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Statements.Spin.Means
public import SigmaModel.Statements.Cost.Angles

/-!
# Smooth directions

p.mob.direction/i–ii (L5270–L5277, proof L5282–L5348), and e.mob.der (L5308–L5311).
All deterministic direction maps are built on lifted cells. The moments of those maps
and their derivatives refer to the full microscopic law, the level-zero history marginal.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal Matrix.Norms.L2Operator

namespace SigmaModel

noncomputable section

/-- A radial mollifier exists, and its associated normalization has the bounds in L5297–L5303.
The compact smooth density gives integrability. -/
def MobNormalizer.Stmt : Prop :=
  (∃ ρ : ℝ → ℝ, IsMobMollifier ρ) ∧
  ∀ (n : ℕ) (ρ : ℝ → ℝ), IsMobMollifier ρ → ∀ c b : ℝ,
    0 < c → 1 < b → 3 * c * mobEpsilon b < 1 / 2 →
      ContDiff ℝ ∞ (mobNormalize ρ c b : Amb n → Amb n) ∧
      ∀ z : Amb n, ‖mobNormalize ρ c b z‖ ≤ 1 ∧
        ‖fderiv ℝ (mobNormalize ρ c b) z‖ ≤ (1 - 3 * c * mobEpsilon b)⁻¹ ∧
        (1 - 2 * c * mobEpsilon b ≤ ‖z‖ →
          mobNormalize ρ c b z = ‖z‖⁻¹ • z)

/-- p.mob.direction/i, L5271 and L5297–L5301. Input `MobNormalizer.Stmt`.
The same explicit recursion applies to all tori, including translated or wrapped cells. -/
def MobDirectionSmooth.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 2 ≤ L → ∀ (ρ : ℝ → ℝ), IsMobMollifier ρ →
    ∀ (c : ℝ), 0 < c → ∀ (B : ℕ → ℝ) (j : ℕ),
    (∀ k ≤ j, 1 < B k ∧ 3 * c * mobEpsilon (B k) < 1 / 2) →
    let y := mobDirection (n := n) (L := L) ρ c B j
    ContDiff ℝ ∞ y ∧
      ∀ q : Config (MobOffset (L ^ j)) n, ‖y (ambient q)‖ ≤ 1 ∧
        ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, y (ambient (rotConfig g q)) = g (y (ambient q))

/-- Fixed-scale norm and adjacent estimates (L5273, L5282).
Inputs `SpinMeanCloseness.Stmt`, `LocChords.Stmt`, `LocPrefixExtension.Stmt`.
The mean direction is Borel, including at zero, and each bound is finite.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobMeanCloseness.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ p : ℝ, 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε → ∀ j, Bmin ≤ B j →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], MobRectWindow L s.N j t w (B j) Pper →
    ∀ a : Site t w,
      let Q := square a (L ^ j)
      let μ := torusLaw β t w n
      eLpNorm (fun q => mobMean (mobAmplitude n β (B j)) Q q - meanDir q Q)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C / B j) ∧
      eLpNorm (fun q => meanDir q Q - mobRightDir a (L ^ j) q)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C / Real.sqrt (B j))

/-- p.mob.direction/i, L5274, L5284–L5307.
Inputs `MobRadial.Stmt` at a higher accuracy, `MobMeanCloseness.Stmt`, `CostAngleChord.Stmt`,
`CostPathDyadicCount.Stmt` and `MobNormalizer.Stmt`. The explicit recursion and
the bounded Borel direction give measurable errors under the finite law.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobDirectionCloseness.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ c₀ > (0 : ℝ), ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ), IsMobMollifier ρ →
    ∀ p M : ℝ, 2 ≤ p → 0 < M →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε → ∀ j, Bmin ≤ B j →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], MobRectWindow L s.N j t w (B j) Pper →
    ∀ a : Site t w,
      eLpNorm (fun q => mobDirection (L := L) ρ c B j (ambient (mobCellSpins a q)) -
        meanDir q (square a (L ^ j))) (ENNReal.ofReal p) (torusLaw β t w n) ≤
        ENNReal.ofReal (C * (B j) ^ (-M))

/-- e.mob.der, L5308–L5311. Uses the high-order alignment and length tests in L5291–L5308.
The inequality is for the actual local derivative; the map is smooth by `MobNormalizer.Stmt`.
The input `m` is the length of the average of the unsmoothed child directions. -/
def MobNormalizerDerivative.Stmt : Prop :=
  ∀ (n : ℕ) (ρ : ℝ → ℝ), IsMobMollifier ρ → ∀ c b : ℝ,
    0 < c → 1 < b → 3 * c * mobEpsilon b < 1 / 2 →
    ∀ (z e : Amb n) (m : ℝ), ‖e‖ = 1 → m ≤ 1 →
    1 - (3 / 2 : ℝ) * c * mobEpsilon b ≤ m →
    ‖z - m • e‖ ≤ c * mobEpsilon b / 2 →
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 40 ∧
      ‖fderiv ℝ (mobNormalize ρ c b) z -
        (mobDenom ρ c b m)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (mobProjection e)‖ ≤
        C * ‖z - m • e‖

/-- p.mob.direction/ii, L5313–L5322. The one-step moment comparison for any
vector tangent to the parent direction. The inputs are the projected angular second
moment, the child chord fourth moment, and the length of the child average.
This finite deterministic comparison uses the cancellation of the derivative at `α = 1`. -/
def MobProjectionStep.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ order ≥ (2 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (e : Sph n) (v : ι → Sph n) (α m : ℝ),
    1 / 2 ≤ α → α ≤ 1 → 1 / 2 ≤ m → m ≤ 1 →
    ∀ w : Amb n, ‖w‖ = 1 → inner ℝ (e : Amb n) w = 0 →
    let P := mobProjection (e : Amb n)
    let M := (Fintype.card ι : ℝ)⁻¹ •
      ∑ d, Matrix.vecMulVec (v d : Amb n) (v d : Amb n)
    let Δ := ‖P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P‖
    let Q := fun d => Matrix.toEuclideanLin (mobProjection (v d : Amb n)) w
    |(Fintype.card ι : ℝ)⁻¹ * (∑ d, (Real.sqrt α / m * ‖Q d‖) ^ order) - 1| ≤
      C * (Δ + |m - α ^ spinNu n 1| + (1 - α) ^ 2 +
        (Fintype.card ι : ℝ)⁻¹ * ∑ d, ‖(v d : Amb n) - (e : Amb n)‖ ^ 4)

/-- p.mob.direction/ii, L5275–L5277, L5313–L5348. Derivative products run along
`costLevels`, with factors from `MobNormalizerDerivative.Stmt` and `MobProjectionStep.Stmt`.
Inputs also include
`MobProjectionGram.Stmt`, `MobDerivativeTelescope.Stmt`, and `MobGramBlocks.Stmt`.
The Gram error is Borel by `MobDirectionSmooth.Stmt` and the mean direction convention.
Its finite moment is over the full law.
The normalization constant is the one used by the direction estimate.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobDirectionGram.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ c₀ > (0 : ℝ), ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ), IsMobMollifier ρ →
    ∀ p : ℝ, 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε → ∀ j, Bmin ≤ B j →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], MobRectWindow L s.N j t w (B j) Pper →
    ∀ a : Site t w,
      eLpNorm (fun q => mobGram (B j / β) (mobDirection (L := L) ρ c B j) (mobCellSpins a q) -
        mobProjection (mobRightDir a (L ^ j) q))
        (ENNReal.ofReal p) (torusLaw β t w n) ≤ ENNReal.ofReal (C * mobEpsilon (B j))

end

end SigmaModel
