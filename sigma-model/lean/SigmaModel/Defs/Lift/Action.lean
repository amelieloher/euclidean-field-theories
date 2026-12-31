module

public import SigmaModel.Defs.Lift.One

/-!
# The four terms of the flat action (e.lift.flat, L3883–L3898).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel

noncomputable section

/-- The full folded input form on the auxiliary square; no truncation in this comparison term. -/
noncomputable def LiftStepData.fullKinetic {n L : ℕ} [NeZero L] (D : LiftStepData n L) :
    Matrix ((liftAux L D.strength).Grp 0) ((liftAux L D.strength).Grp 0) ℝ :=
  let T := (liftAux L D.strength).per 0
  Matrix.of (foldKernel T.lift T.proj (convKer D.form))

/-- The four terms of the exponent. -/
inductive LiftActionPart where
  | kinetic
  | cost
  | poly
  | remainder

/-- The value of one term. Their sum is `D.chart.action q + D.chart.cost q V`. -/
def LiftActionPart.value {n L : ℕ} [NeZero L] (D : LiftStepData n L) (part : LiftActionPart)
    (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n) : ℝ :=
  let T := (liftAux L D.strength).per 0
  let σ := 1 + Real.log D.strength
  match part with
  | .kinetic => spinActionFold T (fun x q => D.strength / 2 * ∑ z ∈ spinActionSites σ,
      spinActionKernel σ D.form z * inner ℝ (q x : Amb n) (q (x + z))) q
  | .cost => D.chart.cost q V
  | .poly => spinActionFold T (fun x q => spinActionMain D.rules D.level σ D.strength D.form x q -
      D.strength / 2 * ∑ z ∈ spinActionSites σ,
        spinActionKernel σ D.form z * inner ℝ (q x : Amb n) (q (x + z))) q
  | .remainder => spinActionFold T (spinActionTranslate D.remainder) q

/-- The quadratic part of one term in the flat coordinates. -/
def LiftActionPart.quadratic {n L : ℕ} [NeZero L] (D : LiftStepData n L) (part : LiftActionPart)
    (w : LiftChart.Coord ((liftAux L D.strength).Grp 1) n → ℝ)
    (ξ : LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ) : ℝ :=
  match part with
  | .kinetic => (∑ i, ξ i * (Matrix.of (spinCovCoords n D.fullKinetic) *ᵥ ξ) i) / 2
  | .cost => (∑ j : LiftChart.Coord ((liftAux L D.strength).Grp 1) n,
      (w j - ∑ x, D.chart.avg j.1 x * ξ (x, j.2)) ^ 2) / 2
  | _ => 0

end
end SigmaModel
