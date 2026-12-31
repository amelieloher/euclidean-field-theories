module

public import SigmaModel.Statements.Cluster.Grid
public import SigmaModel.Statements.Bg.Complex.McShane
public import SigmaModel.Statements.Bg.Lattice.TorusPaths
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Local changes and the quaternion homotopy
u.s1415.homotopy and u.s1415.badlocal, L6153–L6163.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace SigmaModel

/-- u.s1415.homotopy, L6155. Input: Bg.TorusPaths.Stmt. The detour
uses the full periodic grid. Clipping the grid to a half-open box can force
a longer detour near its boundary. -/
def ScreenGridRouting.Stmt : Prop :=
  ∀ (a b t w S : ℕ) [NeZero t] [NeZero w], ScreeningTorus a b S t w →
    ∀ o : Site t w,
    let G := screenGrid o S Finset.univ
    ∀ x ∈ G, ∀ y ∈ G, ∃ (m : ℕ) (p : Fin (m + 1) → Site t w),
      m ≤ 2 * siteDist x y ∧ p 0 = x ∧ p (Fin.last m) = y ∧
        (∀ i, p i ∈ G) ∧ ∀ i : Fin m, siteDist (p i.castSucc) (p i.succ) = 1

/-- u.s1415.homotopy, L6155, used at L6163 via L6087.
Inputs: ScreenGridRouting.Stmt, ScreenLabelAction.Stmt, Bg.Quaternion.Stmt,
Bg.McShane.Stmt and
Bg.TorusPaths.Stmt. The rotation is smooth in time and its skew velocity
has one Lipschitz constant for all translates, spacings and assignments. -/
def ScreenHomotopy.Stmt : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (o : Site t w) (v : Site a b) (old new : ScreenLabels (Site a b)),
    screenAgreesOff (screenUnitBall v) old new →
    let X := screenBox S (screenVertex o S v)
    let G := screenGrid o S Finset.univ
    ∃ (R : ℝ → Site t w → Amb n ≃ₗᵢ[ℝ] Amb n)
      (B : ℝ → Site t w → Amb n →L[ℝ] Amb n),
      (∀ x, R 0 x = LinearIsometryEquiv.refl ℝ _) ∧
      (∀ τ x, (x ∉ G ∨ siteMaxDist x (screenVertex o S v) > 2 * S) →
        R τ x = LinearIsometryEquiv.refl ℝ _) ∧
      (∀ τ, ∀ x ∈ G, ∀ q,
        R τ x q = Bg.quaternionSpin hn
          (screenContractArc τ (screenRelativeArc o S old new x)) q) ∧
      (∀ x ∈ G, ∀ q, R 1 x q = Bg.quaternionSpin hn (screenRelativeArc o S old new x) q) ∧
      (∀ x, ContDiff ℝ ∞ fun τ => (R τ x).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ screenGrid o S X,
        deriv (fun r => (R r x).toContinuousLinearEquiv.toContinuousLinearMap) τ =
          (B τ x).comp ((R τ x).toContinuousLinearEquiv.toContinuousLinearMap)) ∧
      (∀ τ, ∀ x ∈ X, Bg.SpinSkew (B τ x)) ∧
      (∀ τ, ∀ x ∈ screenInnerBoundary X, B τ x = 0) ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ X, ∀ y ∈ X,
        ‖B τ x - B τ y‖ ≤ K / S * siteDist x y

/-- u.s1415.badlocal, L6153. Input: ScreenLabelEnergy.Stmt. The two restored
assignments agree with old outside the unit ball and one differs from old
in energy by more than half the threshold. This is finite algebra. -/
def ScreenBadRestore.Stmt : Prop :=
  ∀ (a b : ℕ) [NeZero a] [NeZero b], 3 ≤ a → 3 ≤ b →
    ∀ (F : ScreenLabels (Site a b) → ℝ),
    (∃ (C : ℝ) (f : Site a b → ScreenLabels (Site a b) → ℝ),
      (∀ g, F g = C + ∑ v, f v g) ∧
      ∀ v g h, (∀ x ∈ screenCorners v, g x = h x) → f v g = f v h) →
    ∀ (ε : ℝ) (v : Site a b) (old : ScreenLabels (Site a b)), screenBadAt F ε v →
    ∃ new, screenAgreesOff (screenUnitBall v) old new ∧ ε / 2 < |F new - F old|

/-- u.s1415.badlocal, L6157. Inputs: ScreenGridMarginal.Stmt,
ScreenGridCells.Stmt and ScreenHomotopy.Stmt. All changed cell factors lie
strictly inside the box. The omitted factors cancel in the density quotient.
The exterior used for the box marginal may be arbitrary. -/
def ScreenBadRatio.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β : ℝ) (o : Site t w) (v : Site a b) (old new : ScreenLabels (Site a b)),
    screenAgreesOff (screenUnitBall v) old new →
    ∀ (η q : Config (Site t w) n),
      let X := screenBox S (screenVertex o S v)
      let G := screenGrid o S Finset.univ
      screenLocalRatio hn β o S X η q old new =
        screenLocalRatio hn β o S Finset.univ η q old new ∧
      (∀ x ∉ X, screenChanged hn o S G old new q x = q x)

/-- u.s1415.badlocal, L6153–L6157. Inputs: ScreenBadRestore.Stmt,
ScreenBadRatio.Stmt and ScreenLabelAction.Stmt. The witness is a measurable
finite union on the box, including under each conditional law on that box.
Actual label badness implies this event for every initial label assignment. -/
def ScreenBadLocal.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β ε : ℝ) (o : Site t w) (v : Site a b) (η : Config (Site t w) n),
      let X := screenBox S (screenVertex o S v)
      let G := screenGrid o S Finset.univ
      let bad := fun q => screenBadWitness hn β ε o S η q v
      MeasurableSet {q | bad q} ∧
      MeasurableSet {q : Config X n | bad (glue X q η)} ∧
      (∀ q q' : Config (Site t w) n, Set.EqOn q q' X → (bad q ↔ bad q')) ∧
      (∀ η' q : Config (Site t w) n, bad q ↔ screenBadWitness hn β ε o S η' q v) ∧
      ∀ (q : Config (Site t w) n) (old : ScreenLabels (Site a b)),
        let σ := screenRotate hn o S G old true (G.restrict q)
        screenBadAt (screenLogWeight hn β o S η σ) ε v → bad q

/-- u.s1415.badlocal, L6157: the union over old and new local labels is finite with a number of
terms that does not depend on the periods. -/
def ScreenBadUnion.Stmt : Prop :=
  ∀ (n a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hn : 3 ≤ n), ScreeningTorus a b S t w →
    ∀ (β ε : ℝ) (o : Site t w) (v : Site a b),
      (screenLocalPairs v).card ≤ 4 ^ 34 ∧
      ∀ η q : Config (Site t w) n, screenBadWitness hn β ε o S η q v ↔
        ∃ p ∈ screenLocalPairs v,
          ε / 2 < |screenLocalRatio hn β o S (screenBox S (screenVertex o S v)) η q p.1 p.2|

end SigmaModel
