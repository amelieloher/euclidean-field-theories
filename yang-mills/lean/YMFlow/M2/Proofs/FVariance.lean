module

public import YMFlow.M2.Proofs.FVariance.Assembly

/-!
# x.fvariance (05:136-143)

The least energy of `F = ρ(U(p))` at the levels `m ≤ M` of an exit flow, (e.fvariance) and
(e.responsevalue). The work is in the helpers: `Least` (the least-energy fields, from l.hs), `Facts`
(the plaquette observable, the variance, the estimates), `Assembly` (`of_kmDomain`); `KmDomain` is the
first conjunct of l.km.
-/

public section

namespace YMFlow.M2.Proofs.FVariance

/-- **x.fvariance** (05:136-143), from l.hs, x.covexp, x.sigma, l.torusmoment, p.composed and l.km. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.HSBound.Stmt N) → (_root_.YMFlow.M2.CovExp.Stmt N ε K) →
    (_root_.YMFlow.M2.Sigma.Stmt N ε K) → (_root_.YMFlow.M2.TorusMoment.Stmt N ε K) →
    (_root_.YMFlow.M2.Composed.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    _root_.YMFlow.M2.FVariance.Stmt N ε K :=
  fun _ _ _ hB hCov hSig hTM hComp hKm => of_kmDomain hB hCov hSig hTM hComp hKm.1

end YMFlow.M2.Proofs.FVariance
