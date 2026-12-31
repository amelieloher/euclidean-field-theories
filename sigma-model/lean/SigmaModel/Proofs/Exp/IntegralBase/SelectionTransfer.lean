module

public import SigmaModel.Proofs.Exp.IntegralBase.MarginalMoment
public import SigmaModel.Proofs.Exp.IntegralBase.Marginal

/-! The actual localized test passed to density transfer, L1487–L1514. -/

public section

namespace SigmaModel.IntegralBase

open Classical MeasureTheory
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) (base : Config G' n) (A : G' → Option Lattice) (a b : ℝ)

local notation "B" => X.selections.support C
local notation "m" => StepOn.patternOf C
local notation "I" => readSites X B C
local notation "ηType" => Config (X.fixed B m) n
local notation "ZType" => (X.free B m × Fin n → ℝ)

@[expose] def UnitDirections {j : ℕ} (A : Fin j → G' → Skew n) : Prop :=
  ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖

/-- The verified properties of the localized integrand, for all fixed physical inputs. -/
structure LocalTests (r : ℕ) : Prop where
  outLocal : ∀ q, DependsOn (fun V => localIntegrand X C base A a b V q) (B : Set G')
  measurable : Measurable fun p : Config G' n × Config G n =>
    localIntegrand X C base A a b p.1 p.2
  inLocal : ∀ V, DependsOn (localIntegrand X C base A a b V) ((I ∪ X.fixed B m : Finset G) : Set G)
  small : ∀ V q, localIntegrand X C base A a b V q ≠ 0 →
    ∀ x ∈ physicalSites X B C, X.turnSq V q x ≤ (3*X.Kc*X.u)^2
  smooth : ∀ V q j (R : Fin j → G' → Skew n),
    ContDiffAt ℝ r (localPull X C base A a b R V q) 0
  bounded : ∃ M : ℝ, ∀ V q, ∀ j ≤ r, ∀ R : Fin j → G' → Skew n, UnitDirections X R →
    ‖iteratedFDeriv ℝ j (localPull X C base A a b R V q) 0 (fun i => Pi.single i 1)‖ ≤ M

/-- The local read buffer at the point of differentiation. -/
@[expose] def readGood (V : Config G' n) : Prop :=
  ∀ x ∈ I, wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ B ∧
    X.IsGood ⟨B,m,V,fun y => X.parent V y⟩ (wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x})

/-- The conclusion of the density transfer on the particular localized selection, with its
failure majorant. -/
@[expose] def MarginalTransfer {r : ℕ} (md : ℕ) (Cd : ℝ) : Prop :=
  ∀ C base A a b, LocalTests X C base A a b r →
    ∀ (V : Config G' n) (η : Config (X.fixed (X.selections.support C) (StepOn.patternOf C)) n),
      readGood X C V →
      ∀ D Km C₀ w N,
        (∀ Z, ∀ j ≤ r, ∀ R : Fin j → G' → Skew n, UnitDirections X R →
          ‖iteratedFDeriv ℝ j (localPull X C base A a b R V
            (X.sample (X.selections.support C) (StepOn.patternOf C) V η Z)) 0
              (fun i => Pi.single i 1)‖ ≤ majorant X C V η D Km C₀ w N Z) →
        Integrable (fun Z => majorant X C V η D Km C₀ w N Z * (1+noiseSize X C V Z)^md)
          (X.noise n (X.selections.support C) (StepOn.patternOf C)) →
        JetAt r X.u' (marginal X C base A a b η) V
          (Cd * (X.big+(readSites X (X.selections.support C) C).card)^md *
            ∫ Z, majorant X C V η D Km C₀ w N Z * (1+noiseSize X C V Z)^md
              ∂X.noise n (X.selections.support C) (StepOn.patternOf C))

/-- The compulsory jet evaluated on the pattern of a base selection. -/
@[expose] def MarkForSelection (Km : ℝ) : Prop :=
  ∀ C, X.selections.IsBase C → ∀ A,
    (∀ Y k, A Y = some k → k ∈ X.g.block) →
    ∀ V q, (∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff V f‖ < 4*X.u') →
      JetAt 8 X.u' (fun W => X.marked ⟨X.selections.support C,StepOn.patternOf C,W,q⟩
        (fixedAct X C) A) V (markedAmplitude X C Km)

/-- The simultaneous-failure estimate on the read set of a base selection. -/
@[expose] def FailureForSelection (md mf : ℕ) (Cf : ℝ) : Prop :=
  ∀ C, X.selections.IsBase C → ∀ V,
    (∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff V f‖ < 4*X.u') →
    ∀ η : Config (X.fixed (X.selections.support C) (StepOn.patternOf C)) n,
      MeasurableSet (failureEvent X C V η) ∧
      ∫⁻ Z in failureEvent X C V η, ENNReal.ofReal ((1+noiseSize X C V Z)^md)
        ∂X.noise n (X.selections.support C) (StepOn.patternOf C) ≤
          ENNReal.ofReal (Cf * (1 + (readSites X (X.selections.support C) C).card)^mf *
            Real.exp (-X.p^2/Cf * (failures C).card))

end SigmaModel.IntegralBase
