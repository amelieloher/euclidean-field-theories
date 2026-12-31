module

public import SigmaModel.Defs.Step.Restore

/-! The scalar and energy split of the nominal family (L2084–L2090). -/

public section

namespace SigmaModel.Restoration

open scoped Classical

theorem nominal_sub_poly {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)
    (d c : 𝕜) :
    let A : TermFamily 𝕜 n Lattice := fun o Q E _ =>
      if Q = Periods.plane.ball R.M o ∧ E = Periods.plane.bondsIn (Periods.plane.ball R.M o)
      then d else 0
    let B : TermFamily 𝕜 n Lattice := fun o Q E V => c * R.energyRaw o Q E V
    R.nominal d c - R.polyRaw ((R.b : 𝕜) + c) = A + B := by
  dsimp only
  funext o Q E V
  simp only [Pi.sub_apply, Pi.add_apply, Restoration.nominal, add_sub_cancel_right]

end SigmaModel.Restoration
