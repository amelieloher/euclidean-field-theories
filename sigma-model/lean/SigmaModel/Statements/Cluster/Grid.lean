module

public import SigmaModel.Defs.Cluster.Labels
public import SigmaModel.Statements.Bg.Laws.CondTower
public import SigmaModel.Statements.Bg.Sphere.Uniform
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Grid densities and label actions
x.s1415.grid, x.s1415.labels, L6083 and L6143–L6153.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace SigmaModel

/-- x.s1415.grid, L6083 and L6095–L6096. Inputs: condLaw, productUnif,
Bg.CondLawKernel.Stmt, Bg.ParametricIntegralJet.Stmt. The exponential is bounded on the finite spin
products, and the normalizing denominator is positive. The extension is in the grid spins. -/
def ScreenGridMarginal.Stmt : Prop :=
  ∀ (n t w : ℕ), 3 ≤ n → ∀ (β : ℝ) (X G : Finset (Site t w)), G ⊆ X →
    (Measurable fun p : Config (Site t w) n × Config G n =>
      screenGridDensity β X G p.1 p.2) ∧
    ∀ η : Config (Site t w) n,
      (∀ σ, 0 < screenGridDensity β X G η σ) ∧
      (∃ P : (G → Amb n) → ℝ, ContDiff ℝ ∞ P ∧
        ∀ σ : Config G n, P (Bg.ambientConfig σ) = screenGridDensity β X G η σ) ∧
      (condLaw β X η).map (fun q => G.restrict (glue X q η)) =
        (productUnif G n).withDensity (fun σ => ENNReal.ofReal (screenGridDensity β X G η σ))

/-- x.s1415.grid and x.s1415.labels, L6083 and L6143–L6151.
Inputs: screenGrid, screenBox, screenCellInterior. These conditions give the
separated Gibbs regions for Bg.CondSeparated.Stmt, also at spacing one. -/
def ScreenGridCells.Stmt : Prop :=
  ∀ (a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w],
    ScreeningTorus a b S t w → ∀ o : Site t w,
    let G := screenGrid o S Finset.univ
    let I := screenCellInterior (a := a) (b := b) o S
    (∀ x, x ∉ G ↔ ∃! v, x ∈ I v) ∧
    (∀ v z, v ≠ z → Disjoint (I v) (I z)) ∧
    (∀ v z, v ≠ z → ∀ x ∈ I v, ∀ i : Fin 2, x + step t w i ∉ I z) ∧
    (∀ v : Site a b, (screenBox S (screenVertex o S v)).card = (10 * S) ^ 2) ∧
    ∀ x : Site t w, ∀ v ∈ screenCorners (screenOwner a b o S x),
      siteMaxDist x (screenVertex o S v) ≤ S

/-- x.s1415.labels, L6147–L6151. Inputs: Bg.Quaternion.Stmt and
Bg.ProductRotation.Stmt (the compiled survey Forms.lean also proves the
sitewise invariance). Measurability and inverse identities hold for every label. -/
def ScreenLabelAction.Stmt : Prop :=
  (∀ g h : ZMod 4,
    screenEdgeArc g h 0 = screenAxisArc (screenLabelAngle g) ∧
    screenEdgeArc g h 1 = screenAxisArc (screenLabelAngle h) ∧
    ∀ τ : ℝ, ‖screenEdgeArc g h τ‖ = 1) ∧
  ∀ (n a b t w S : ℕ) (hn : 3 ≤ n) (o : Site t w)
    (G : Finset (Site t w)) (g : ScreenLabels (Site a b)),
    (∀ inverse, MeasurePreserving (screenRotate hn o S G g inverse)
      (productUnif G n) (productUnif G n)) ∧
    Function.LeftInverse (screenRotate hn o S G g true) (screenRotate hn o S G g false) ∧
    Function.RightInverse (screenRotate hn o S G g true) (screenRotate hn o S G g false)

/-- x.s1415.labels, L6151. Inputs: ScreenGridMarginal.Stmt and
ScreenLabelAction.Stmt. The label space carries its finite discrete sigma algebra. -/
def ScreenLogWeightMeasurable.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (o : Site t w),
    let G := screenGrid o S Finset.univ
    letI : MeasurableSpace (ScreenLabels (Site a b)) := ⊤
    Measurable fun p : (Config (Site t w) n × Config G n) × ScreenLabels (Site a b) =>
      screenLogWeight hn β o S p.1.1 p.1.2 p.2

/-- x.s1415.labels, L6151–L6153. Inputs: ScreenGridCells.Stmt,
ScreenGridMarginal.Stmt, ScreenLabelAction.Stmt, Bg.CondSeparated.Stmt and
Bg.CondLawRotation.Stmt. Compactness gives integrability of each Gibbs factor;
positivity makes all logarithms valid. -/
def ScreenLabelEnergy.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
      (σ : Config (screenGrid o S Finset.univ) n),
    let F : ScreenLabels (Site a b) → ℝ := screenLogWeight hn β o S η σ
    (∀ k : ZMod 4, ∀ g, F (fun v => k + g v) = F g) ∧
    ∃ (C : ℝ) (f : Site a b → ScreenLabels (Site a b) → ℝ),
      (∀ g, F g = C + ∑ v, f v g) ∧
      ∀ v g h, (∀ x ∈ screenCorners v, g x = h x) → f v g = f v h

end SigmaModel
