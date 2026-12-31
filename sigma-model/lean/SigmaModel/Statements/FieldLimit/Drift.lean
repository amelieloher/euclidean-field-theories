module

public import SigmaModel.Statements.FieldLimit.Observed
public import SigmaModel.Statements.FieldLimit.Lift
public import SigmaModel.Statements.Field.Dual
public import SigmaModel.Statements.Main

/-! # p.field.drift and e.field.score (L7971–L7975, L8036–L8083) -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace SigmaModel

/-- e.field.score (L8036–L8049), the local score before the forward expectation.
Use `RegularSetup.liftSpinActionInput` for `SpinActionSmoothing.Stmt` and
`LocChords.Stmt` for each undifferentiated chord. `SpinActionKernelSpec.Stmt`
and the exponential symbol bound give the absolute row estimates.
The marginal and score are Borel by the smooth observation laws. -/
def FieldKineticScore.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P D M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (p : ℝ), 2 ≤ p → ∃ C₀ P₀ : ℝ, 0 < C₀ ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
    let s : StepScales n := ⟨L, H, P, D, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b B Y κ C O ε →
    ∀ (k t : ℕ) [NeZero t], k ≤ s.N → B₀ ≤ B k →
    let T := towerSide L t k
    let X := rectChain T T
    X.IsAdmitted K.grid s A k → LocMargin L s.N k (T 0) (T 0) (B k) Pper →
    ∀ (z : Lattice),
      let μ := X.locMarginal (n := n) K.grid b β k
      eLpNorm (fun q => X.fieldScore K.grid b β k ((X.per k).proj z) q -
        B k • ∑' v, κ k v • (q ((X.per k).proj (z + v)) : Amb n))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C₀

/-- p.field.drift (L8077–L8082), conditional dual bound to full-law resolvent bound.
The local error source has measurable L² representatives. Use
`PointGlobal.Stmt` with `Bg.TorusDisintegration.Stmt` and
`FieldTransfer.Stmt` on the exterior neighbours only. -/
def FieldDriftGlobal.Stmt : Prop :=
  ∀ (n R : ℕ) [NeZero R], 3 ≤ n → 3 ≤ R → ∀ (β r : ℝ), 0 < β → 0 < r →
    let μ := torusLaw β R R n
    ∀ (Q : Finset (Site R R)) (V : Config (Site R R) n → EuclideanSpace ℂ (Fin n)),
      Measurable V → MemLp V 2 μ →
    ∀ (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ),
      Bg.Spectrum.IsFormCalculus (gradGraph μ) P →
    ∀ (v : Fin n → FunL2 μ), (∀ i, (v i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => V q i) →
      ENNReal.ofReal (Real.sqrt (∑ i, ‖P (fieldDualSymbol (pointTime β r)) (v i)‖ ^ 2)) ≤
        eLpNorm (pointDual β r Q V) 2 μ

/-- p.field.drift (L7971–L7975, L7978–L8082).
Use `FieldDriftPatch.Stmt`, `FieldTransfer.Stmt` and `FieldDriftGlobal.Stmt`
in `fieldDrift_of_patch`. The patch input uses `RegularSetupExists.Stmt`,
`LiftFamilyExists.Stmt`, `FieldPatch.Stmt` and the dyadic score estimate.
Integration by parts on the smooth finite sum supplies generator representatives
in the complex L² component classes. -/
def FieldDrift.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ a : ℝ, 0 < a → ∃ β₀ c₀ : ℝ, 0 < β₀ ∧ 0 < c₀ ∧
    ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ) (ζ h : E2 → ℝ),
      IsMobMollifier ρ → IsFieldCutoff ζ → IsAnchorWeight h →
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (S : ℕ → ℝ), (∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
    let k := fieldLevel L r B
    let m := fieldSide L r B
    let T := pointTime β r
    let μ := torusLaw β R R n
    let Y := fieldSmooth (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    ∀ (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ), Bg.Spectrum.IsFormCalculus (gradGraph μ) P →
    ∀ f : E2 → ℝ, ContDiff ℝ 4 f → fieldJet 4 f < (⊤ : ℝ≥0∞) →
      ∃ y a d : Fin n → FunL2 μ,
        (∀ i, (y i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => (Y f q i : ℂ)) ∧
        (∀ i, Bg.Spectrum.IsGenerator (gradGraph μ) (y i) (a i)) ∧
        (∀ i, (d i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => (Y (fieldLap f) q i : ℂ)) ∧
        ENNReal.ofReal (Real.sqrt (∑ i, ‖P (fieldDualSymbol T) (T • a i - d i)‖ ^ 2)) ≤
          ENNReal.ofReal (C / m) * fieldJet 4 f

/-- p.field.drift (L8082–L8083), apply the global dual comparison with the torus
Gibbs disintegration. -/
theorem fieldDriftGlobal_of (tower : Bg.TorusDisintegration.Stmt) (global : PointGlobal.Stmt) :
    FieldDriftGlobal.Stmt := by
  intro n R _ hn _ β r hβ hr _ Q V hV hV₂ P hP v hv
  have : IsProbabilityMeasure (torusLaw β R R n) := isProbabilityMeasure_torusLaw (by omega) β R R
  exact (global n R R (by omega) (Fin n) β r hβ hr (torusLaw β R R n)
    (tower n (by omega) β R R) Q V hV hV₂).2.2 P hP v hv

end SigmaModel
