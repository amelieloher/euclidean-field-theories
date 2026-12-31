module

public import SigmaModel.Defs.Cluster.Reversal
public import SigmaModel.Statements.Cluster.Expansion

/-!
# Reversal across disconnected components
u.s1415.reversal, L6175–L6177.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- u.s1415.reversal, L6177. Inputs: ScreenGridCells.Stmt and Bg.CondSeparated.Stmt.
The first coordinate and its products are bounded and measurable. This includes
sites of the grid, whose spins are fixed by the update. -/
def ScreenCellIndependence.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
      (σ : Config (screenGrid o S Finset.univ) n) (g : ScreenLabels (Site a b))
      (x y : Site t w), screenOwner a b o S x ≠ screenOwner a b o S y →
    let ν := screenSpinFiber hn β o S η σ g
    (∫ q, screenSpinProduct hn x y q ∂ν) =
      (∫ q, screenFirst hn (q x) ∂ν) * (∫ q, screenFirst hn (q y) ∂ν)

/-- u.s1415.reversal, L6177. Inputs: ScreenLabelAction.Stmt,
Bg.Quaternion.Stmt and Bg.CondLawRotation.Stmt. A common generator at the four
corners rotates the closed cell. On the grid this acts on the fixed spin;
in the interior it transports the original conditional law. -/
def ScreenCellMeanFlip.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
      (σ : Config (screenGrid o S Finset.univ) n) (g h : ScreenLabels (Site a b))
      (x : Site t w) (j : Bool),
    (∀ v ∈ screenCorners (screenOwner a b o S x), h v = (if j then 1 else 0) + g v) →
    (∫ q, screenFirst hn (q x) ∂(screenSpinFiber hn β o S η σ h)) =
      (if j then -1 else 1) *
        (∫ q, screenFirst hn (q x) ∂(screenSpinFiber hn β o S η σ g))

/-- u.s1415.reversal, L6177. Inputs: ScreenCellIndependence.Stmt,
ScreenCellMeanFlip.Stmt, ScreenIncrement.Stmt and ScreenPosteriorSymmetry.Stmt.
This is the zero numerator of the conditional spin product. It includes
zero-weight selection slices. ScreenJointSelection.Stmt identifies the law;
all spin tests are bounded. -/
def ScreenReversal.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
      (e : Site a b ≃ Fin (Fintype.card (Site a b)))
      (σ : Config (screenGrid o S Finset.univ) n) (J : Finset (Site a b)) (x y : Site t w),
    ¬ screenConnects screenUnitBall J
      (screenCorners (screenOwner a b o S x)) (screenCorners (screenOwner a b o S y)) →
    let W := screenIncrement e (screenLogWeight hn β o S η σ)
    (∑ g, screenPosteriorWeight W J g *
      ∫ q, screenSpinProduct hn x y q ∂(screenSpinFiber hn β o S η σ g)) = 0

/-- u.s1415.reversal, L6177, in the normalized conditional spin law.
Inputs: ScreenReversal.Stmt and ScreenSpinPosteriorLaw.Stmt.
The first-coordinate product is continuous on a compact spin space. -/
def ScreenConditionalReversal.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β : ℝ) (o : Site t w) (η : Config (Site t w) n)
      (e : Site a b ≃ Fin (Fintype.card (Site a b)))
      (σ : Config (screenGrid o S Finset.univ) n) (J : Finset (Site a b)) (x y : Site t w),
    ¬ screenConnects screenUnitBall J
      (screenCorners (screenOwner a b o S x)) (screenCorners (screenOwner a b o S y)) →
    let W := screenIncrement e (screenLogWeight hn β o S η σ)
    0 < (∑ g, screenPosteriorWeight W J g) →
    (∫ q, screenSpinProduct hn x y q ∂(screenSpinPosterior hn β o S η e σ J)) = 0

end SigmaModel
