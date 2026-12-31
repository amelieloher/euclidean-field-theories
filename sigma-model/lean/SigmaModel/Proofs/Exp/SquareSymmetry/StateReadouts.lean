module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateKernels

/-! Transport of gradients and masks in the sampled configurations (L1032–L1038, L1752). -/

public section

namespace SigmaModel.ExpSquareSymmetry

variable {n : ℕ} {D : StepData} {h : Code} (s : StepState n Lattice Lattice)

local notation "s'" => pushState D.g h s

theorem stateFineDiff (e : EdgeOf Lattice) :
    Periods.plane.diff (s').q (D.g.symBond h e) = sign h e • Periods.plane.diff s.q e := by
  have he := fine_diff D.g h (s').q e
  have hq : (fun x => (s').q (D.g.symSite h x)) = s.q :=
    funext (stateq (D := D) (h := h) s)
  rw [hq] at he
  exact he

theorem stateCoarseDiff (f : EdgeOf Lattice) :
    Periods.plane.diff (s').V (symEdge h f) = sign h f • Periods.plane.diff s.V f := by
  have he := coarse_diff h (s').V f
  have hq : (fun Y => (s').V (symMap h Y)) = s.V :=
    funext (stateV (D := D) (h := h) s)
  rw [hq] at he
  exact he

theorem stateFineNorm (e : EdgeOf Lattice) :
    ‖Periods.plane.diff (s').q (D.g.symBond h e)‖ = ‖Periods.plane.diff s.q e‖ := by
  rw [stateFineDiff s e, sign_norm]

theorem stateCoarseNorm (e : EdgeOf Lattice) :
    ‖Periods.plane.diff (s').V (symEdge h e)‖ = ‖Periods.plane.diff s.V e‖ := by
  rw [stateCoarseDiff s e, sign_norm]

theorem stateFineMask (R u : ℝ) (e : EdgeOf Lattice) :
    Periods.plane.mask R u (s').q (D.g.symBond h e) = Periods.plane.mask R u s.q e := by
  have he := fine_mask D.g h R u (s').q e
  have hq : (fun x => (s').q (D.g.symSite h x)) = s.q :=
    funext (stateq (D := D) (h := h) s)
  rw [hq] at he
  exact he

theorem stateCoarseMask (R u : ℝ) (e : EdgeOf Lattice) :
    Periods.plane.mask R u (s').V (symEdge h e) = Periods.plane.mask R u s.V e := by
  have he := coarse_mask h R u (s').V e
  have hq : (fun Y => (s').V (symMap h Y)) = s.V :=
    funext (stateV (D := D) (h := h) s)
  rw [hq] at he
  exact he

end SigmaModel.ExpSquareSymmetry

