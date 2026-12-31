module

public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Statements.Spin.Errors
public import SigmaModel.Defs.Spin.Divergence

/-!
# Radial averages

p.mob.radial (L5163–L5169, proof L5170–L5264), e.mob.ref (L5173–L5184),
e.mob.average (L5222–L5236), u.s1213.combine (L5186–L5220).
The averaged weak divergence only differentiates input spins, conditional on the output.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- p.mob.radial's class of radial tests (L5164). Growth is only needed away from the unit sphere.
The normalization `x ↦ ‖x‖⁻¹ x`, made zero at the origin, belongs to this class. -/
def MobRadialTest {n : ℕ} (Ψ : Amb n → Amb n) (ψ : ℝ → ℝ) : Prop :=
  Measurable Ψ ∧ (∃ C ≥ (0 : ℝ), ∃ d : ℕ, ∀ x, ‖Ψ x‖ ≤ C * (1 + ‖x‖) ^ d) ∧
    ∃ δ > (0 : ℝ), ContDiffOn ℝ ∞ ψ (Set.Ioo (1 - δ) (1 + δ)) ∧
      ∀ x, |‖x‖ ^ 2 - 1| < δ → Ψ x = ψ (‖x‖ ^ 2) • x

/-- Degree-one data from `SpinPrediction.Stmt`, restricted to start level zero
(L5173–L5184). One action and one test serve every depth and admissible period.
The score bound keeps the same action available for `SpinDivergenceTransfer.Stmt`. -/
def MobReferenceFamily {n : ℕ} (L : ℕ) [NeZero L] (K : StepRules) (s : StepScales n)
    (A β : ℝ) (b B : ℕ → ℝ) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
    (O : ℕ → StepOps Lattice Lattice) (cg : ℝ) (p : ℝ≥0) (M A' A₀ Cscore Cmom : ℝ)
    (K' d : ℕ) (Pper b₀ Bmom : ℝ)
    (R : ∀ i, (spinActionPatch (1 + Real.log (B i)) 0 → Amb n) → ℝ)
    (T : SpinPredictionData n 1 K.grid b 0) : Prop :=
  (∀ i ≤ s.N, b₀ ≤ B i → ContDiff ℝ ∞ (R i) ∧
    (∀ q : Config (spinActionPatch (1 + Real.log (B i)) 0) n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
      R i (Bg.ambientConfig (rotConfig g q)) = R i (Bg.ambientConfig q)) ∧
    (∀ (v : LocWord (spinActionPatch (1 + Real.log (B i)) 0) n)
      (q : Config (spinActionPatch (1 + Real.log (B i)) 0) n), v.IsUnit → v.length ≤ 6 →
      spinNoise (b i) ^ v.length * |Bg.rotWord v (R i) (Bg.ambientConfig q)| ≤
        A₀ * spinNoise (b i) ^ 6 * (1 + Real.log (B i)) ^ d) ∧
    ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
      let X := rectChain t w
      X.IsAdmitted K.grid s A i →
      LocMargin L s.N i (t 0) (w 0) (B i) Pper →
      SpinScoreLe K X β b i (fun x q =>
        spinActionMain K i (1 + Real.log (B i)) (b i) (κ i) x q +
          spinActionTranslate (R i) x q) p (Cscore * (b i) ^ (-M - 5))) ∧
  ∀ j ≤ s.N, b₀ ≤ B j →
    (∀ m < j, SpinNextTest C T (fun r =>
      let i := 0 + r
      spinLevelLaw L K i (O i) (κ i) (b i) (1 + Real.log (B i)) cg (R i) 1) m) ∧
    SpinPredictionTests C B j A' K' T ∧
    ∀ (t w : ℕ → ℕ) [∀ k, NeZero (t k)] [∀ k, NeZero (w k)],
      let X := rectChain t w
      X.IsAdmitted K.grid s A j →
      LocMargin L s.N j (t 0) (w 0) (B j) Pper →
      Bmom ≤ B j → SpinPredictionMoments C B j β p M Cmom X T

/-- e.mob.ref (L5173–L5184). Use `SpinPrediction.Stmt` at degree one,
`SpinErrorFields.Stmt`, `SpinGroupedErrors.Stmt`, `SpinErrorSum.Stmt` and
`LocPrefixExtension.Stmt`.
Use the same tests and remainder laws for the reduction and centred contraction.
Group the absolute weights by ancestor on the actual period. The finite smooth tests and
the history law give measurability and integrability. For the corrected statement and L5164–5166, calibrate
the radial coefficient at order two on the first allowed depth (L5263). For another
moment compare the two expansions at that depth on a common sufficiently long period.
The order-two lower bound on the averaged mean bounds the difference of coefficients by
the target error. Keep the calibrated coefficient and then average to greater depths. -/
def MobReference.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ →
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ p M : ℝ, 2 ≤ p → 2 < M → ∀ (p' : ℝ≥0) (M' : ℝ), p ≤ p' → M + 3 ≤ M' →
    ∀ (A' A₀ Cscore Cmom : ℝ) (K' d : ℕ), 0 < A' → 0 < A₀ → 0 < Cscore → 0 < Cmom →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∀ b₀ Bmom : ℝ, 1 < b₀ → b₀ ≤ Bmom →
    ∃ Bmin : ℝ, Bmom ≤ Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ R T, MobReferenceFamily L K s A β b B κ C₀ O cg p' M' A' A₀ Cscore Cmom K' d
      Pper b₀ Bmom R T →
    ∀ k ≤ s.N, Bmin ≤ B k → ∀ (t w : ℕ) [NeZero t] [NeZero w],
      let S := towerSide L t k
      let W := towerSide L w k
      MobRectWindow L s.N k (S 0) (W 0) (B k) Pper →
      let X := rectChain S W
      let μ := X.locHistoryLaw (n := n) K.grid b β k
      ∀ (r : ℕ) (hr : r ≤ k) (a : Lattice),
        let U := fun q : X.LocHistory k n =>
          spinMeanVector 0 (L ^ k) (mobAmplitude n β (B r)) X a none (q ⟨0, by omega⟩)
        let V := fun q : X.LocHistory k n =>
          (mobAmplitude n β (B r))⁻¹ • spinCellMean (L ^ k) a none (fun x =>
            T.amplitude r x • (WithLp.toLp 2 fun i : Fin n =>
              T.eval (X.per r) r x (q ⟨r, Nat.lt_succ_of_le hr⟩) (fun _ => i)))
        eLpNorm (U - V) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C * ((Real.sqrt (B r))⁻¹ / (L : ℝ) ^ (k - r) + (B r) ^ (-M)))

/-- u.s1213.combine, L5186–L5220 and L5237–L5240. Radial polynomial approximation
and merging produce a single translated output test. Inputs `MobReference.Stmt`,
`SpinErrorEnergy.Stmt`, `SpinOutputRegular.Stmt`, `SpinDivergenceTransfer.Stmt`,
`SpinAuxPotentialBound.Stmt` and `SpinMeanCloseness.Stmt`. The test precedes the period and the
averaging depth. Its ambient derivative bound is only read on the sphere product.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobRadialReduction.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (Ψ : Amb n → Amb n) (ψ : ℝ → ℝ), MobRadialTest Ψ ψ → ∀ M : ℝ, 2 < M →
    ∃ (shift : ℕ) (gap : ℝ), 0 < gap ∧
    ∀ p : ℝ, 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ i, let j := i + shift
    j ≤ s.N → Bmin ≤ B j →
    let S := spinWindow 0 (spinRadius 1 (b j))
    ∃ W : (S → Amb n) → Amb n,
      SpinCOne W ∧ (∀ q : Config S n, ‖W (ambient q)‖ ≤ C ∧
        (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, W (ambient (rotConfig g q)) = g (W (ambient q))) ∧
        ∀ v : S × Fin n, ‖fderiv ℝ W (ambient q) (FormCalc.frame q v)‖ ≤ C * (B i) ^ 2) ∧
      ∀ (k : ℕ) (hj : j ≤ k), Bmin ≤ B k → gap * Real.log (B i) ≤ ((k - j : ℕ) : ℝ) →
      ∀ (t w : ℕ) [NeZero t] [NeZero w],
        let T := towerSide L t k
        let W₀ := towerSide L w k
        MobRectWindow L s.N k (T 0) (W₀ 0) (B k) Pper →
        let X := rectChain T W₀
        let μ := X.locHistoryLaw (n := n) K.grid b β k
        ∀ a : Lattice,
          let U := fun q : X.LocHistory k n =>
            spinCellMean (L ^ (k - i)) a none (fun x =>
              Ψ (spinMeanVector 0 (L ^ i) (mobAmplitude n β (B i)) X x none
                (q ⟨0, by omega⟩)))
          let V := fun q : X.LocHistory k n =>
            spinCellMean (L ^ (k - j)) a none (fun x => W fun y =>
              q ⟨j, Nat.lt_succ_of_le hj⟩ ((X.per j).proj (x + y.1)))
          eLpNorm (U - V) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * (B i) ^ (-M - 1))

/-- p.mob.radial (L5163–L5169, L5261–L5264). The corrected statement chooses one coefficient before the
moment, target level, period and position. A threshold is required at the final level
as in L5149. Inputs `MobReference.Stmt`, `MobRadialReduction.Stmt`,
`SpinErrorEnergy.Stmt`, `SpinCentredContraction.Stmt`, and the radius-multiplier
version of `SpinDivergenceTransfer.Stmt`.
`MobMeanNested.Stmt` and `SpinMeanCloseness.Stmt` identify and bound the averaged mean.
Polynomial growth and compactness give integrability at each finite scale.
Use `LocPrefixExtension.Stmt` at the final depth to obtain an admitted history. -/
def MobRadial.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (Ψ : Amb n → Amb n) (ψ : ℝ → ℝ), MobRadialTest Ψ ψ → ∀ M : ℝ, 2 < M →
    ∃ Cgap Ca : ℝ, 0 < Cgap ∧ 0 ≤ Ca ∧
    ∃ α : ℝ → ℕ → ℝ, (∀ β, α β 0 = ψ 1) ∧
    ∀ p : ℝ, 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C₀ O ε →
    ∀ (i k : ℕ), i ≤ k → k ≤ s.N → Bmin ≤ B k → Cgap * Real.log (B i) ≤ ((k - i : ℕ) : ℝ) →
      |α β i - ψ 1| ≤ Ca / B i ∧
      ∀ (t w : ℕ) [NeZero t] [NeZero w], MobRectWindow L s.N k t w (B k) Pper →
      ∀ a : Site t w,
        let X := fun a' q => mobMean (mobAmplitude n β (B i)) (square a' (L ^ i)) q
        let E := fun q => mobAverage a (L ^ i) (L ^ (k - i))
          (fun a' => Ψ (X a' q) - α β i • X a' q)
        eLpNorm E (ENNReal.ofReal p) (torusLaw β t w n) ≤
          ENNReal.ofReal (C * (B i) ^ (-M))

end

end SigmaModel
