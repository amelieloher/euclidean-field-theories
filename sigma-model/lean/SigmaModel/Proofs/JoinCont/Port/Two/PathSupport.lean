module

public import SigmaModel.Statements.JoinCont.PathAssembly

/-! # Shared path operations for `JoinContExteriorStages` and `JoinContCrudeJoin`
Transfer a constant collar and widen a homotopy (P2:L4156–4160, C5).

-/

public section

open Set

namespace SigmaModel.JoinContExteriorStages

/-- Agreement outside a smaller disk transfers a constant collar. -/
theorem collar_transfer {v w : JoinContField} {l r : ℝ} {c : Sph 3} (hlr : l < r)
    (h : EqOn v w (joinContDisk l)ᶜ) (hv : JoinContCollar v r c) : JoinContCollar w r c := by
  obtain ⟨d, hd, hdr, hv⟩ := hv
  refine ⟨min d (r - l), lt_min hd (by linarith), (min_le_left _ _).trans_lt hdr, fun x hx => ?_⟩
  rw [← hv x (hx.trans_le (min_le_left _ _))]
  refine (h ?_).symm
  have := (abs_lt.1 (hx.trans_le (min_le_right _ _))).1
  simp only [joinContDisk, mem_compl_iff, Metric.mem_closedBall, dist_zero_right]; linarith

/-- A homotopy remains valid with larger support and a larger energy cap. -/
theorem widen_homotopy {R H H' : ℝ} {S T : Set E2} {v w : JoinContField}
    {p : ℝ → JoinContField} (h : JoinContHomotopy R S H v w p)
    (hST : S ⊆ T) (hH : H ≤ H') : JoinContHomotopy R T H' v w p :=
  (joinContHomotopyCalculus _ _ _ _ _ _ h).2.2.2.2 T H' hST hH

end SigmaModel.JoinContExteriorStages
