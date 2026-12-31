module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Statements.Bg.Gauss.FlatCutoff
public import SigmaModel.Statements.Bg.Sphere.DerivativeBounds

/-!
# Local actions

u.s89.rough-action and l.spin.action (L3251–L3285). The truncated compensated
polynomials reuse `polyTermOn`. The clipped smooth remainder uses the bulk
families of the Step prefix. These expressions are independent of the period.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel

noncomputable section

/-- Coordinates of the kinetic term retained at radius sigma to the fifth power. -/
def spinActionSites (σ : ℝ) : Finset Lattice :=
  (spinWindow 0 ⌈σ ^ 5⌉₊).filter (fun x => euclNorm x ≤ σ ^ 5)

/-- Truncate the kinetic kernel and restore zero mass at the diagonal. -/
def spinActionKernel (σ : ℝ) (κ : Lattice → ℝ) (z : Lattice) : ℝ :=
  if z = 0 then -∑ y ∈ (spinActionSites σ).erase 0, κ y
  else if z ∈ spinActionSites σ then κ z else 0

/-- The radius supporting the clipped smooth bulk terms. -/
def spinActionPatch (σ : ℝ) (x : Lattice) : Finset Lattice := spinWindow x ⌈σ ^ 6⌉₊

/-- The unmasked, truncated action per anchor, without the smooth remainder. -/
def spinActionMain {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ) (κ : Lattice → ℝ)
    (x : Lattice) (q : Config Lattice n) : ℝ :=
  b / 2 * ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z * inner ℝ (q x : Amb n) (q (x + z)) +
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
    ∑' v : Fin p.2 → Site 0 0 × Site 0 0,
      if (∑ j, (euclNorm (toLattice (v j).1) + euclNorm (toLattice (v j).2))) ≤ σ ^ 5 then
        K.poly i p.1 p.2 v * polyTermOn K.sym v (toPlane x) (fun y => q (toLattice y))
      else 0

/-- The edge mask of a clipped bulk term. It is one for chords at most 2u. -/
def spinActionMask {n : ℕ} (u : ℝ) (X : Finset (EdgeOf Lattice))
    (q : Config Lattice n) : ℝ :=
  ∏ e ∈ X, Bg.descendingCutoff 1 2 (‖Periods.plane.diff q e‖ / u - 1)

/-- The rough smooth remainder per anchor, before averaging. -/
def spinActionRough {n : ℕ} (Y : BulkPart ℝ n) (M : ℕ) (u σ : ℝ)
    (x : Lattice) (q : Config Lattice n) : ℝ :=
  ∑ P ∈ (spinActionPatch σ x).powerset,
    ∑ X ∈ ((spinActionPatch σ x ×ˢ (Finset.univ : Finset (Fin 2)))).powerset,
      if Periods.plane.sites X ⊆ P ∧ Periods.plane.load M P ≤ σ ^ 3 then
        Y.smooth x P X q * spinActionMask u X q
      else 0

/-- Fold any single local formula about each torus anchor and sum it there. -/
def spinActionFold {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)
    (A : Lattice → Config Lattice n → ℝ) (q : Config G n) : ℝ :=
  ∑ x : G, A (T.lift x) (fun y => q (T.proj y))

/-- Turn an ambient function of a patch at zero into its translate at an anchor. -/
def spinActionTranslate {n : ℕ} {S : Finset Lattice} (F : (S → Amb n) → ℝ)
    (x : Lattice) (q : Config Lattice n) : ℝ :=
  F (fun y => q (x + y.1))

end

end SigmaModel
