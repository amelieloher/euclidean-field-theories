module

public import SigmaModel.Defs.Lift.Completion
public import SigmaModel.Defs.Lift.Moments
public import SigmaModel.Statements.Lift.One

/-!
# Gluing and growth of the error

p.lift.one/error, L3993–L3995 and L4058–L4068.
e.lift.offset, L4096–L4104 and L4117.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel

/-- p.lift.one/error, L3993–L3995, L4018–L4020 and L4058–L4059. On the event `𝒜_Y`, the joint
divergence of the lift in the local
action is that of the uncut lift on the completion, which is coherent about `V_Y`. Inputs
`LiftUncutRange`, `LiftOneRange`, `LiftChartReadout`; the relevant cutoffs equal one
with zero derivative. `LiftChords` supplies measurability of the good event. -/
def LiftGluing.Stmt : Prop :=
  open Classical in
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ) (J : ℕ),
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef) →
    D.strength / 2 ≤ D.nextStrength → D.nextStrength ≤ 2 * D.strength →
    ∀ (X : TorusChain) (i : ℕ), LiftPatchPeriod D X i →
    ∀ (α : LiftLabel (X.Grp (i + 1)) n) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n),
      let S := liftGluingBlocks D X i α.1
      X.LiftGood D.grid D.strength D.nextStrength i S q V →
      let V' := liftCompleteOutput D X i α.1 S V
      let q' := liftCompleteInput D X i α.1 S q V
      D.chart.IsCoherent (V α.1) V' ∧
      (∀ x, 0 < inner ℝ (V' (D.chart.parent x) : Amb n) (q' x : Amb n)) ∧
      ‖D.chart.coordinates q' V'‖ ≤ Real.log D.strength ^ 2 ∧
      liftJointDiv (fun q V => spinActionFold (X.per i) D.localAction q -
          Real.log (X.locTransition (fun _ => D.grid) (fun _ => D.strength) i q V))
        (D.kernel X i) (Pi.single α 1) q V =
      liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V) D.uncut
        (Pi.single (0, α.2) 1) q' V'

/-- p.lift.one/error and e.lift.offset, L3993–L3995, L4064, L4096–L4104 and L4117.
The error and its
iterated derivatives are bounded pointwise by a power of `b`, with exponent before the order and
accuracy. Use `r = 0` off the event in `LiftOneErrorApprox`, and the higher orders in
`LiftOffsetNear`. Inputs `LocActionDerivative`, `LocBlockDerivative`, `LiftOneSmooth`,
and `LiftOneRange`.
The bound is pointwise. Smoothness and finite periods give measurability and finite moments. -/
def LiftErrorGrowth.Stmt : Prop :=
  open Classical in
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (c C Q : ℝ), 0 < c → c ≤ C → 1 ≤ Q →
    ∀ r : ℕ, ∃ E : ℕ, ∀ (J : ℕ) (Cjet : ℕ → ℝ), ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (R : StepRules) (β : ℝ) (b : ℕ → ℝ) (κ : ℕ → Lattice → ℝ)
      (Cfree : ℕ → Lattice → Lattice → ℝ) (Jh : ℕ) (X : TorusChain),
      R.grid = (fun _ => ordinaryGrid φ L) → X.IsCompatible R.grid Jh → b 0 = β →
      (∀ i ≤ Jh, 1 ≤ b i) → (∀ i < Jh, b i ≤ Q * b (i + 1) ∧ b (i + 1) ≤ Q * b i) →
      ∀ i < Jh, ∀ (D : LiftStepData n L), D.Matches R b κ Cfree i →
        D.IsLocal φ A F σpoly Bpoly d Cjet → D.order = J → D.upper = C →
        (∀ V, Bg.MatrixInSpectralInterval c C (D.chart.precision V)) →
        b₀ ≤ b i → LiftPatchPeriod D X i →
        ∀ (α : LiftLabel (X.Grp (i + 1)) n) (w : List (LiftLabel (X.Grp (i + 1)) n)), w.length = r →
        ∀ q V, |liftAlongWord (D.kernel X i) w
          (X.liftError R.grid b β i (D.kernel X i) (Pi.single α 1)) q V| ≤ K * (b i) ^ E

end SigmaModel
