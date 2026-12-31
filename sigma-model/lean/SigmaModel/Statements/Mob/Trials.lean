module

public import SigmaModel.Defs.Cost.Cells
public import SigmaModel.Statements.Mob.Radial
public import SigmaModel.Statements.Mob.Residual
public import SigmaModel.Statements.FormCalc.Subdivision

/-!
# The wave scales and trials

x.s1213.scales (L5479–L5504, L5566–L5576) and l.mob.trials/i–iv
(L5507–L5516, proof L5518–L5560). Profiles are deterministic. The conditional errors
are bounded by measurable majorants under the full law, so there is no supremum over profiles.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate

namespace SigmaModel

noncomputable section

/-- x.s1213.scales, L5485–L5496. Inputs `GridRemaining.Stmt`,
`LocFullPeriodMargin.Stmt` and the radial gap constant. The corrected statement fixes the margin order
before the stiffness threshold. The use at `2*r` starts at the same large-stiffness regime. -/
def MobWaveScales.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ H : ℝ, 2 ≤ H →
    ∀ (m : ℕ), 1 ≤ m → ∀ Cgap : ℝ, 0 < Cgap →
    ∀ D₂ : ℝ, 2 * Cgap * Real.log L < D₂ →
    ∀ Pper : ℝ, 0 < Pper → ∃ C Bmin : ℝ, 0 < C ∧ 1 < Bmin ∧
    ∀ (β r : ℝ) (B : ℕ → ℝ),
    let N := gridTop n L H β
    let j := ⌊Real.logb L r⌋₊
    H ≤ β → 1 ≤ r → r ≤ (L : ℝ) ^ N →
    (∀ q ≤ N, IsRemaining n β ((L : ℝ) ^ q) (B q)) → Bmin ≤ B j →
    ∀ (R : ℕ), IsFullWeakPeriod n L m H β R →
    ∃ Bᵣ, IsRemaining n β r Bᵣ ∧
      let J := mobWaveBoxLevel L r Bᵣ
      let b := B J
      let s := (L : ℝ) ^ J
      let i := mobWaveMiddleLevel L r b
      let k := mobWaveFineLevel L i b D₂
      k ≤ i ∧ i ≤ j ∧ j ≤ J ∧ J ≤ N ∧ 1 < b ∧
      2 * r ≤ (L : ℝ) ^ N ∧ 2 * L ^ J ≤ R ∧
      LocMargin L N J R R b Pper ∧
      |b - Bᵣ| + |B k - b| + |B j - b| ≤ C * (1 + Real.log b) ∧
      r / s ≤ C * mobEpsilon b ∧ s / r ≤ C / mobEpsilon b ∧
      (0 < i → (L : ℝ) ^ i ≤ r / b ^ 2) ∧
      (0 < k → Cgap * Real.log (B k) ≤ ((i - k : ℕ) : ℝ)) ∧
      |mobilityScale n β b / mobilityScale n β (B j) - 1| ≤ C * mobEpsilon b

/-- The phase-independent trial bounds use counting scalar products on the box.
They include the estimates of L5510–L5513 and the profile difference in L5549. -/
inductive MobTrialEstimate
  | value | gradient | projectedDifference | projected | pairing

/-- One trial conclusion. Each scalar is interpreted at a fixed exterior.
The ambient trial extension is evaluated only on the square. -/
def MobTrialEstimate.At {R n L : ℕ} [NeZero L] (kind : MobTrialEstimate)
    (ρ : ℝ → ℝ) (c₀ β r scalar : ℝ) (B : ℕ → ℝ) (J k : ℕ) (a : Site R R)
    (b c : Site R R → ℂ) (η : Config (Site R R) n) (E : ℝ) : Prop :=
  let Q := square a (L ^ J)
  let ν := condLaw β Q η
  let F := mobTrialDirection (L := L) ρ c₀ B k (L ^ (J - k)) scalar a Q c
  let e := mobRightDir a (L ^ J) η
  let Rot := mobTrialRotation e
  let aSq := ‖Matrix.toEuclideanLin Rot e‖ ^ 2
  let θ := mobilityScale n β (B J)
  let t := B J / β
  let ξ := Real.sqrt ((β / r ^ 2) / θ)
  let V := mobTrialProjected β t Q η Rot b
  let DF := mobTrialGradient ν F
  match kind with
  | .value => ξ * ‖FormCalc.funCls ν (fun q => mobTrialWave Q c q - F (ambient q))‖ ≤ E
  | .gradient => |θ⁻¹ * ‖DF‖ ^ 2 - aSq * ∑ x ∈ Q, ‖c x‖ ^ 2| ≤ E
  | .projectedDifference =>
    let bMean := fun x =>
      let D := costCellOf a (L ^ k) x
      (D.card : ℂ)⁻¹ * ∑ y ∈ D, b y
    ‖V - mobTrialProjected β t Q η Rot bMean‖ ≤ E
  | .projected => ‖V‖ ^ 2 ≤ aSq * (∑ x ∈ Q, ‖b x‖ ^ 2) + E
  | .pairing => ‖((Real.sqrt θ)⁻¹ : ℂ) * ⟪V, DF⟫_ℂ -
      (aSq : ℂ) * ∑ x ∈ Q, conj (b x) * c x‖ ≤ E

/-- The order-four radial input for `e_D` at the fine and intermediate levels.
The corrected statement fixes the same coefficient at every moment, admissible target and translated grid.
Uses `MobRadial.Stmt` with the Borel radial normalization and the positive amplitude. -/
def MobTrialRadialControl {n : ℕ} (φ : ℝ → ℝ) (K : StepRules)
    (L : ℕ) [NeZero L] (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst A : ℝ) (σ : ℕ → ℕ → ℝ)
    (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef)
    (H P D M₀ gap : ℝ) (α : ℝ → ℕ → ℝ) : Prop :=
  (∀ β, α β 0 = 1) ∧ ∃ Ca ≥ (0 : ℝ), ∀ p ≥ (2 : ℝ),
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ (R : ℕ) [NeZero R] (i k : ℕ), k ≤ i → Bmin ≤ B i →
    MobRectWindow L s.N i R R (B i) Pper →
    (k = 0 ∨ gap * Real.log (B k) ≤ ((i - k : ℕ) : ℝ)) →
    |α β k - 1| ≤ Ca / B k ∧ ∀ a : Site R R,
      eLpNorm (fun q => mobAverage a (L ^ k) (L ^ (i - k)) (fun a' =>
        meanDir q (square a' (L ^ k)) -
          α β k • mobMean (mobAmplitude n β (B k)) (square a' (L ^ k)) q))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C / (B k) ^ 4)

/-- The radial coefficient used in the local wave tests, L5491–L5496 and L5521–L5524.
Input `MobRadial.Stmt`. This also gives the coefficient used in Section 19 at L8116–L8119.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobTrialRadial.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ gap > (0 : ℝ), ∃ α,
      MobTrialRadialControl (n := n) φ K L Ag F cg cs Cst A σ κ C₀ O ε H P D M₀ gap α

/-- Quantifier order for L5507–L5516. The estimates allow the same smoothing constant, gap and
coefficient. These precede all moment orders and margins. The scalar equals one at level zero.
For other levels the
normalization and approximation of the radial coefficient come from `MobRadial.Stmt`.
The conditional majorants absorb measurability and integrate using `Bg.CondTower`.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobTrialStatement (kinds : Set MobTrialEstimate) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (m : ℕ), 1 ≤ m →
    ∀ ρ : ℝ → ℝ, IsMobMollifier ρ →
    ∃ cMin > (0 : ℝ), ∀ c₀ ≥ cMin,
    ∀ gap : ℝ, 0 < gap → ∀ (α : ℝ → ℕ → ℝ),
    MobTrialRadialControl (n := n) φ K L Ag F cg cs Cst A σ κ C₀ O ε H P D M₀ gap α →
    ∀ D₂ : ℝ, 2 * gap * Real.log L < D₂ →
    ∀ C₁ p : ℝ, 0 < C₁ → 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ (R : ℕ) [NeZero R] (r Bᵣ : ℝ) (J i k : ℕ),
    MobTrialWindow n L m H β r D₂ Bᵣ Pper B R J i k →
    Bmin ≤ B J → 0 < α β k ∧ ∀ a : Site R R,
      let Q := square a (L ^ J)
      ∀ b' c' : Site R R → ℂ,
        MobProfileBound Q r C₁ (L ^ J) b' → MobProfileBound Q r C₁ (L ^ J) c' →
        ∀ kind ∈ kinds,
          let error := match kind with
            | .value => (L : ℝ) ^ J / (r * (B J) ^ (3 / 2 : ℝ))
            | .projectedDifference => (B J) ^ (-2 : ℝ)
            | _ => mobEpsilon (B J)
          MobExteriorBound (n := n) β Q p (C * error)
            (kind.At (L := L) ρ c₀ β r (mobAmplitude n β (B k) / α β k) B J k a b' c')

/-- l.mob.trials/i, L5510 and L5521–L5531. Inputs `MobRadial.Stmt`,
`MobDirectionCloseness.Stmt`, `SpinMeanCloseness.Stmt`, and
`FormCalc.MomentsPositive.Stmt` in the full law. `Bg.CondTower.Stmt` gives conditional Jensen. -/
def MobTrialValue.Stmt : Prop := MobTrialStatement {.value}

/-- l.mob.trials/ii, L5511 and L5533–L5539. Inputs `MobDirectionGram.Stmt`,
`MobMeanCloseness.Stmt` and `CostAngleChord.Stmt`. `MobExteriorBound` gives measurability. -/
def MobTrialGradient.Stmt : Prop := MobTrialStatement {.gradient}

/-- l.mob.trials/iii, L5541–L5549. The dyadic profile telescope uses
`FormCalc.CostSub.Stmt` and `CostTraceRate.Stmt` on the finer cells.
`MobExteriorBound` gives measurability. -/
def MobTrialProjectedDifference.Stmt : Prop := MobTrialStatement {.projectedDifference}

/-- l.mob.trials/iii, L5512 and L5551. Uses `MobTrialProjectedDifference.Stmt`,
`FormCalc.CostSub.Stmt`,
`MobMatrix.Stmt` and `CostTraceRate.Stmt`. `MobExteriorBound` gives measurability. -/
def MobTrialProjected.Stmt : Prop := MobTrialStatement {.projected}

/-- l.mob.trials/iv, L5513 and L5553–L5559. Inputs `MobTrialGradient.Stmt`,
`MobDirectionSmooth.Stmt` and `MobTrialProjectedDifference.Stmt`. The conditional pairing
uses square-integrable gradient and rotation classes. `MobExteriorBound` gives measurability. -/
def MobTrialPairing.Stmt : Prop := MobTrialStatement {.pairing}

/-- l.mob.trials/i–iv, L5507–L5516, proof L5518–L5560. Synchronize constants in the five trial
estimates. The same trial and the measurable exterior envelopes serve all the conclusions. -/
def MobTrials.Stmt : Prop := MobTrialStatement Set.univ

end

end SigmaModel
