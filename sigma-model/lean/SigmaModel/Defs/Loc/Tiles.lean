module

public import SigmaModel.Defs.Loc.History
public import SigmaModel.Statements.Bg.Oper.Chessboard

/-! u.s89.rp-obs, u.s89.chessboard-law and l.loc.tiles (L2799-L2805, L3219-L3240). -/

@[expose] public section

namespace SigmaModel

/-- A tile test uses coordinates in one square of side `W`. -/
abbrev LocTileTest (W n : ℕ) := Config (Fin W × Fin W) n → ℝ

/-- Bounded nonnegative tests with actual measurable versions (L3221). -/
def LocTileTest.IsAdmissible {W n : ℕ} (f : LocTileTest W n) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ q, 0 ≤ f q ∧ f q ≤ C

/-- Read a tile in a rectangular torus at a supplied origin, possibly reversing each coordinate. -/
def locTileView {t w n : ℕ} (W : ℕ) (o : Site t w) (flip₁ flip₂ : Bool)
    (q : Config (Site t w) n) : Config (Fin W × Fin W) n := fun a =>
  q (o + (((if flip₁ then W - 1 - a.1.val else a.1.val : ℕ) : ZMod t),
    ((if flip₂ then W - 1 - a.2.val else a.2.val : ℕ) : ZMod w)))

/-- Read tile `z` of a translated tiling, in the alternating orientation used by reflection. -/
def locMirrorTile {a b t w n : ℕ} (W : ℕ) (o : Site t w) (z : Site (2 * a) (2 * b))
    (q : Config (Site t w) n) : Config (Fin W × Fin W) n :=
  locTileView W (o + ((↑(W * z.1.val) : ZMod t), (↑(W * z.2.val) : ZMod w)))
    (z.1.val % 2 == 1) (z.2.val % 2 == 1) q

/-- The two coordinate reflections in a pair of bond cuts (L2799). -/
def locBondReflection {t w : ℕ} (a : Site t w) (d : Fin 2) (x : Site t w) : Site t w :=
  if d = 0 then (2 * a.1 - 1 - x.1, x.2) else (x.1, 2 * a.2 - 1 - x.2)

/-- One half following a bond cut (L2799). -/
def locCutHalf {t w : ℕ} (a : Site t w) (d : Fin 2) : Set (Site t w) :=
  {x | if d = 0 then (x.1 - a.1).val < t / 2 else (x.2 - a.2).val < w / 2}

end SigmaModel
