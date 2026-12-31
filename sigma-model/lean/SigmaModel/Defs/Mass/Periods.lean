module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import SigmaModel.Defs.Plane

/-!
# e.mass.window, e.mass.one, l.mass.sides (L6200–L6239)

The window uses the excess from `Defs.Plane`. A common test is read on a fixed
finite array via reduction of its planar sites. The anchor can cross either seam.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- L6200–L6207. Only legal microscopic periods enter the window. -/
def MassPressureWindow (n : ℕ) (β pressure C₀ : ℝ) (R : ℕ) : Prop :=
  ∀ (t w : ℕ) [NeZero t] [NeZero w], 3 ≤ t → 3 ≤ w →
    (R : ℝ) / 4 ≤ t → t ≤ 2 * R → (R : ℝ) / 4 ≤ w → w ≤ 2 * R →
    0 ≤ excess n β pressure t w ∧ excess n β pressure t w ≤ C₀

/-- Read a spin test on a planar set of sites in a rectangular torus. -/
def massRead {I E : Type*} {n t w : ℕ} (pos : I → Site 0 0) (F : Config I n → E)
    (q : Config (Site t w) n) : E :=
  F fun i => q ((coordInt (pos i).1 : ZMod t), (coordInt (pos i).2 : ZMod w))

/-- Consecutive rows in a rectangle, with complete transverse rows. -/
def massReadRows {E : Type*} {n t w k : ℕ} (a : ℤ) (V : Config (Fin k × ZMod w) n → E)
    (q : Config (Site t w) n) : E :=
  V fun i => q (((a + (i.1.val : ℤ) : ℤ) : ZMod t), i.2)

theorem measurable_massRead {I E : Type*} [MeasurableSpace E] {n t w : ℕ}
    (pos : I → Site 0 0) {F : Config I n → E} (hF : Measurable F) :
    Measurable (massRead (t := t) (w := w) pos F) :=
  hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem measurable_massReadRows {E : Type*} [MeasurableSpace E] {n t w k : ℕ}
    (a : ℤ) {V : Config (Fin k × ZMod w) n → E} (hV : Measurable V) :
    Measurable (massReadRows (t := t) a V) :=
  hV.comp (Measurable.of_eval fun _ => measurable_pi_apply _)

end SigmaModel
