module

public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Screening grids
x.s1415.grid, L6083 and L6151–6157. The finite-box marginal also applies
when the ambient sites form the plane.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Periodic maximum-norm distance, in units of the underlying lattice. -/
def siteMaxDist {t w : ℕ} (x y : Site t w) : ℕ :=
  max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs

/-- Grid lines through the translate o. On a torus each period is a multiple of S. -/
def onScreenGrid {t w : ℕ} (o : Site t w) (S : ℕ) (x : Site t w) : Prop :=
  (x.1 - o.1).valMinAbs % (S : ℤ) = 0 ∨
    (x.2 - o.2).valMinAbs % (S : ℤ) = 0

instance {t w : ℕ} (o : Site t w) (S : ℕ) (x : Site t w) :
    Decidable (onScreenGrid o S x) := by
  unfold onScreenGrid
  infer_instance

/-- The sites of the grid in a region, including those on its inner boundary. -/
def screenGrid {t w : ℕ} (o : Site t w) (S : ℕ) (X : Finset (Site t w)) :
    Finset (Site t w) :=
  X.filter (onScreenGrid o S)

/-- The inner one-bond boundary of a finite region. -/
def screenInnerBoundary {t w : ℕ} (X : Finset (Site t w)) : Set (Site t w) :=
  {x | x ∈ X ∧ ∃ i : Fin 2, x + step t w i ∉ X ∨ x - step t w i ∉ X}

/-- Density of the grid spins against product area, for G contained in X. -/
noncomputable def screenGridDensity {n t w : ℕ} (β : ℝ) (X G : Finset (Site t w))
    (η : Config (Site t w) n) (σ : Config G n) : ℝ :=
  (∫ q, Real.exp (-energyOn β X (glue (X \ G) q (glue G σ η)))
    ∂(productUnif (↑(X \ G : Finset (Site t w))) n)) /
  (∫ q, Real.exp (-energyOn β X (glue X q η)) ∂(productUnif X n))

/-- Legal periodic tori for the decay argument, with a 10S box around every vertex. -/
def ScreeningTorus (a b S t w : ℕ) : Prop :=
  0 < S ∧ 40 ≤ a ∧ 40 ≤ b ∧ t = a * S ∧ w = b * S

/-- Embed a coarse vertex with respect to the grid translate. -/
def screenVertex {a b t w : ℕ} (o : Site t w) (S : ℕ) (v : Site a b) : Site t w :=
  o + ((↑(S * v.1.val) : ZMod t), (↑(S * v.2.val) : ZMod w))

/-- The half-open, translated square of side 10S about the indicated point. -/
def screenBox {t w : ℕ} (S : ℕ) (x : Site t w) : Finset (Site t w) :=
  square (x - ((↑(5 * S) : ZMod t), (↑(5 * S) : ZMod w))) (10 * S)

/-- The coarse vertex at the lower left of the canonical half-open cell of x. -/
def screenOwner (a b : ℕ) {t w : ℕ} (o : Site t w) (S : ℕ) (x : Site t w) :
    Site a b :=
  (↑((x.1 - o.1).val / S), ↑((x.2 - o.2).val / S))

/-- Four corners of a closed cell, indexed by its lower-left vertex. -/
def screenCorners {a b : ℕ} (v : Site a b) : Finset (Site a b) :=
  {v, v + (1, 0), v + (0, 1), v + (1, 1)}

/-- The sites strictly inside the cell. For S=1 the interior is empty. -/
def screenCellInterior {a b t w : ℕ} (o : Site t w) (S : ℕ) (v : Site a b) :
    Finset (Site t w) :=
  square (screenVertex o S v + (1, 1)) (S - 1)

end SigmaModel
