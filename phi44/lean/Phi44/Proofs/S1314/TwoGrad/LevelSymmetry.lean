module

public import Phi44.Defs.S12.Tuned
public import Phi44.Defs.S7.Energy
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S7.Entry.Geometry
import Phi44.Proofs.S7b.Reg.Symmetry

/-!
# Lattice symmetry of the level laws

The first coarse energy and each further block step preserve
lattice symmetry, as required for the stationary test and the
translation of rare events at line 5260.
-/

namespace Phi44.Proofs.TwoGrad

private theorem cast_energy_symmetric {L L' : ℕ} (h : L = L') {H : TorusField L → ℝ}
    (hH : IsLatticeSymmetric H) : IsLatticeSymmetric (transportEnergy h H) := by
  subst L'
  exact hH

/-- All the energies of a finite observation chain are lattice
symmetric up to and including its terminal level. -/
public theorem depthChain_level_symmetric (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) :
    let C := depthChain b Q M mass g
    ∀ j ≤ M, IsLatticeSymmetric (C.H j) := by
  intro C j hj
  change IsLatticeSymmetric (flowEnergy b Q M mass g j)
  induction j with
  | zero => exact Entry.firstEnergy_latticeSymmetric _ mass g
  | succ j ih =>
    rw [flowEnergy_succ _ _ _ _ _ _ hj, stepEnergy_eq _ _ _ _ _ _ hj]
    have hs := (hD b Q M mass g hg).2.2.2 j hj
    rw [stepEnergy_eq _ _ _ _ _ _ hj] at hs
    exact stepReg_rgStep_lattice (cast_energy_symmetric _ (ih (by omega))) hs

end Phi44.Proofs.TwoGrad
