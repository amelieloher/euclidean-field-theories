module

public import Phi44.Proofs.P1.DynExist.Target1
public import Phi44.Proofs.P1.DynExist.Target2
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports

/-!
# Lemma 13.1 (`l.dynlimit`, lines 4463–4470): existence, stationarity and reversibility of the critical dynamics

The torus solutions started from the Gibbs measures of the tuned tori are stationary and reversible; they are driven by the
restrictions of one white noise. On a product space with independent uniform variables, the initial fields of the tori are
coupled with the critical field in `L²` (a Skorokhod-type coupling by disintegration). By the walk bound `(e.iterate)` the
solutions form a Cauchy sequence, locally uniformly in time; the limit solves the critical Langevin equation, has the
growth property, and is reversible at every horizon. The coupling variables are removed by fixing a good value of them
(Fubini; the rational times, then continuity). Stationarity and reversibility of every solution follow from pathwise
uniqueness.
-/

@[expose] public section

namespace Phi44.Proofs

/-- **Lemma 13.1, existence** (`l.dynlimit`, line 4465). -/
theorem criticalLangevinExists_of (h1 : Phi44.CriticalPoint.Stmt) (h2 : Phi44.TunedTori.Stmt)
    (_h3 : Phi44.TunedMass.Stmt) (h4 : Phi44.TunedFlowExists.Stmt) (_h5 : Phi44.FlowExports.Stmt)
    (h6 : Phi44.FreeStateLaw.Stmt) (h7 : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt)
    (h8 : Phi44.TorusLangevinExists.Stmt) (_h9 : Phi44.TorusLangevinUniqueLaw.Stmt)
    (h10 : Phi44.TorusLangevinStationaryReversible.Stmt) (h11 : Phi44.RestrictNoiseIsWhite.Stmt)
    (h12 : Phi44.WalkBounds.Stmt) : Phi44.CriticalLangevinExists.Stmt :=
  DynExist.target1 h1 h2 h4 h6 h7 h8 h10 h11 h12

/-- **Lemma 13.1, stationarity and reversibility** (`l.dynlimit`, line 4465), from pathwise uniqueness `h13`. -/
theorem criticalLangevinStationaryReversible_of (h1 : Phi44.CriticalPoint.Stmt) (h2 : Phi44.TunedTori.Stmt)
    (_h3 : Phi44.TunedMass.Stmt) (h4 : Phi44.TunedFlowExists.Stmt) (_h5 : Phi44.FlowExports.Stmt)
    (h6 : Phi44.FreeStateLaw.Stmt) (h7 : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt)
    (h8 : Phi44.TorusLangevinExists.Stmt) (_h9 : Phi44.TorusLangevinUniqueLaw.Stmt)
    (h10 : Phi44.TorusLangevinStationaryReversible.Stmt) (h11 : Phi44.RestrictNoiseIsWhite.Stmt)
    (h12 : Phi44.WalkBounds.Stmt) (h13 : Phi44.CriticalLangevinUnique.Stmt) :
    Phi44.CriticalLangevinStationaryReversible.Stmt :=
  DynExist.target2 h1 h2 h4 h6 h7 h8 h10 h11 h12 h13

end Phi44.Proofs
