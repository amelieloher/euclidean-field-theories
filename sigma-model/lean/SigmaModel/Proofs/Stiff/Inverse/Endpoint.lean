module

public import SigmaModel.Statements.Stiff.Convexity

/-!
# ConditionalInverse: using the interpolation moments at an endpoint
P2:L2538–2557.
-/

public section

namespace SigmaModel.ConditionalInverse

open SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

/-- At weight zero the interpolated potential is the literal endpoint potential. -/
theorem interpolate_zero (D : ConditionalData g d) (V V' : Config g.Y (d+1))
    (E E' : Frame d g.X) (m : Option ℕ) :
    D.interpolate V V' E E' m 0 =
      match m with | none => D.W V E | some j => D.WM V E j := by
  funext z
  cases m with
  | none => simp [ConditionalData.interpolate]
  | some j =>
    unfold ConditionalData.WM ConditionalData.J
    simp [ConditionalData.interpolate, Pi.add_apply, sub_eq_add_neg]
    ring

end SigmaModel.ConditionalInverse
