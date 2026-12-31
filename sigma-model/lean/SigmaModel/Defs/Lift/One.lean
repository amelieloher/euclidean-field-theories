module

public import SigmaModel.Defs.Lift.Chart
public import SigmaModel.Defs.Lift.Chords
public import SigmaModel.Defs.Lift.Rotations

/-!
# The explicit one-step lift and its uncut correction

p.lift.one/construct, L3989–L4020. At a receiving site all output labels use
one completion and one cutoff. The auxiliary inverse uses the same local action as the
actual step. Sections 11–12 may read the uncut correction independently of the cutoff.
-/

@[expose] public section

open scoped Matrix
namespace SigmaModel

noncomputable section

/-- Prediction truncated in the bulk, then compensated at the parent. -/
def liftTruncatedPred (g : StepGrid) (C : Lattice → Lattice → ℝ) (s : ℝ) (x Y : Lattice) : ℝ :=
  open Classical in
  let kept := fun Z => if g.centreDist x Z ≤ s ^ 6 then g.pred C x Z else 0
  kept Y + if Y = g.index x then 1 - ∑' Z, kept Z else 0

/-- Auxiliary side in coarse units. The maximum supplies a positive default away from the regime
of the construction; at large b the side is `ceil (log b)^40`. -/
def liftAuxSide (b : ℝ) : ℕ := max 1 ⌈(Real.log b) ^ 40⌉₊

instance (b : ℝ) : NeZero (liftAuxSide b) := ⟨by unfold liftAuxSide; omega⟩

/-- Auxiliary square from the input to the output grid. -/
abbrev liftAux (L : ℕ) [NeZero L] (b : ℝ) : TorusChain :=
  rectChain (towerSide L (liftAuxSide b) 1) (towerSide L (liftAuxSide b) 1)

/-- Local action and inverse data at a single observation. R is the supplied local smooth
remainder of `SpinActionSmoothing`, chosen before the period is supplied. -/
structure LiftStepData (n L : ℕ) where
  /-- Rules of the available prefix. -/
  rules : StepRules
  /-- Index of the input level. -/
  level : ℕ
  /-- Strength of the input level. -/
  strength : ℝ
  /-- Strength used to scale the output chords. -/
  nextStrength : ℝ
  /-- Bulk form at the input. -/
  form : Lattice → ℝ
  /-- Covariance of the bulk free step. -/
  covariance : Lattice → Lattice → ℝ
  /-- Remainder from Section 9. Section 9 uses `σ = 1 + log b` to set its range. -/
  remainder : (spinActionPatch (1 + Real.log strength) 0 → Amb n) → ℝ
  /-- Upper endpoint of the chart precision's spectral interval. -/
  upper : ℝ
  /-- Order of the finite inverse. -/
  order : ℕ

namespace LiftStepData

variable {n L : ℕ} (D : LiftStepData n L)

/-- The grid of the step. -/
abbrev grid := D.rules.grid D.level

/-- The local action about a lattice site, used on both the input and auxiliary periods. -/
def localAction (x : Lattice) (q : Config Lattice n) : ℝ :=
  spinActionMain D.rules D.level (1 + Real.log D.strength) D.strength D.form x q +
    spinActionTranslate D.remainder x q

/-- Match local action inputs to the already available observations. -/
def Matches {n L : ℕ} (D : LiftStepData n L) (K : StepRules)
    (b : ℕ → ℝ) (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ) (i : ℕ) :
    Prop :=
  D.rules = K ∧ D.level = i ∧ D.strength = b i ∧ D.nextStrength = b (i + 1) ∧
    D.form = κ i ∧ D.covariance = Cfree i

variable [NeZero L]

/-- Parent chart of this step on its auxiliary square. -/
def chart : LiftChart ((liftAux L D.strength).Grp 0) ((liftAux L D.strength).Grp 1) n :=
  let X := liftAux L D.strength
  let T := X.per 0
  let T' := X.per 1
  { strength := D.strength
    parent := T.blockOf D.grid T'
    kinetic := Matrix.of (foldKernel T.lift T.proj
      (convKer (spinActionKernel (1 + Real.log D.strength) D.form)))
    avg := Matrix.of (foldKernel T'.lift T.proj D.grid.avg)
    action := spinActionFold T D.localAction
    cost := fun q V => -Real.log (X.locTransition (fun _ => D.grid) (fun _ => D.strength) 0 q V) }

/-- The compensated prediction on the auxiliary square. -/
def chartPrediction : LiftKernel ((liftAux L D.strength).Grp 0)
    ((liftAux L D.strength).Grp 1) n :=
  let X := liftAux L D.strength
  fun _ _ => liftPlaneKernel (foldKernel (X.per 0).lift (X.per 1).proj
    (liftTruncatedPred D.grid D.covariance (Real.log D.strength)))

/-- The joint divergence before the inverse is applied. Differentiation precedes clipping. -/
def uncutSource (V : Config ((liftAux L D.strength).Grp 1) n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (z : LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ) : ℝ :=
  open Classical in
  liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V) D.chartPrediction
    (Pi.single α 1) (D.chart.read V z) V

/-- The uncut correction in the positive parent chart. -/
def uncutCorrection : LiftKernel ((liftAux L D.strength).Grp 0)
    ((liftAux L D.strength).Grp 1) n :=
  fun q V x α =>
    let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
    let m := liftGaussianMean P (D.chart.drift V)
    let z := D.chart.coordinates q V
    let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
    let w := liftInverseScalar P m (D.chart.perturbation V) f D.order z
    let u := -(fderiv ℝ (fun y => D.chart.openRead V y x.1) z w)
    liftPlaneCoord x.2 (Bg.spinGenerator (q x.1) u)

/-- Uncut lift on the auxiliary chart. -/
def uncut : LiftKernel ((liftAux L D.strength).Grp 0)
    ((liftAux L D.strength).Grp 1) n :=
  fun q V => D.chartPrediction q V + D.uncutCorrection q V

/-- The relative fine lift uses the representative of the parent followed by the in-block offset. -/
def inputLift (x : (liftAux L D.strength).Grp 0) : Lattice :=
  let X := liftAux L D.strength
  let v := (X.per 0).lift x
  let o := D.grid.index v
  D.grid.mat *ᵥ (X.per 1).lift ((X.per 1).proj o) + (v - D.grid.mat *ᵥ o)

/-- The one-step lift on the actual period. The auxiliary output labels are folded back to
the original period after the common-cutoff multiplication. -/
def kernel (X : TorusChain) (i : ℕ) : LiftKernel (X.Grp i) (X.Grp (i + 1)) n :=
  open Classical in
  fun q V =>
    let T := X.per i
    let T' := X.per (i + 1)
    let Y := liftAux L D.strength
    let s := Real.log D.strength
    liftPlaneKernel (foldKernel T.lift T'.proj (liftTruncatedPred D.grid D.covariance s)) +
      Matrix.of fun x α =>
        let χ := X.liftCutoff D.grid D.strength D.nextStrength i x.1 q V
        if χ = 0 then 0 else
          let v := T.lift x.1
          let o := D.grid.index v
          let center := D.grid.mat *ᵥ o
          let pole := V (T'.proj o)
          let patch := X.liftBlocks D.grid i x.1 (s ^ 14)
          let pull := fun j => T'.proj (o + (Y.per 1).lift j)
          let V' := fun j => if pull j ∈ patch then V (pull j) else pole
          let q' := fun y =>
            let a := T.proj (center + D.inputLift y)
            if T.blockOf D.grid T' a ∈ patch then q a
            else V' ((Y.per 0).blockOf D.grid (Y.per 1) y)
          let x' := (Y.per 0).proj (v - center)
          χ * ∑ j, if pull j = α.1 then D.uncutCorrection q' V' (x', x.2) (j, α.2) else 0

end LiftStepData
end
end SigmaModel

