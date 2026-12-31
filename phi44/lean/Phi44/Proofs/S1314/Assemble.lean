module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.Mobility

/-!
# Assembly of Lemmas 13.1, 13.3, 13.7 and Theorem 13.11

Each conclusion is a conjunction of its component statements.
-/

public section

namespace Phi44.Proofs

/-- Lemma 13.1 (`l.dynlimit`, paper lines 4463–4466). -/
theorem criticalDynamicsAtCriticalMass_of (h1 : CriticalLangevinExists.Stmt)
    (h2 : CriticalLangevinUnique.Stmt) (h3 : CriticalLangevinStationaryReversible.Stmt)
    (h4 : CriticalDynamicsSupBound.Stmt) (h5 : CriticalDynamicsTorusLimit.Stmt) :
    CriticalDynamicsAtCriticalMass.Stmt :=
  ⟨h1, h2, h3, h4, h5⟩

/-- Lemma 13.3 (`l.kernel`, paper lines 4509–4530). -/
theorem kernelAndSymbol_of (h1 : KernelZ4.Stmt) (h2 : KernelTorus.Stmt)
    (h3 : KernelTunedLimit.Stmt) (_h4 : TunedFlowExists.Stmt) : KernelAndSymbol.Stmt :=
  ⟨h1, h2, h3⟩

/-- Lemma 13.7 (`l.infvol`, paper lines 4675–4682). -/
theorem infiniteVolume_of (h1 : InfiniteVolume.partLimits.Stmt)
    (h2 : InfiniteVolume.partBounds.Stmt) (_h3 : TunedFlowExists.Stmt)
    (_h4 : ResponseFamily.ExistsUnique.Stmt) : InfiniteVolume.Stmt :=
  ⟨h1, h2⟩

/-- Theorem 13.11 (`t.mobility`, paper lines 4885–4896). -/
theorem mobility_of (h1 : Mobility.partBound.Stmt) (h2 : Mobility.partExpansion.Stmt)
    (_h3 : TunedFlowExists.Stmt) : Mobility.Stmt :=
  ⟨h1, h2⟩

end Phi44.Proofs
