module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Proofs.HeatOps.Trace
public import YMFlow.M2.Proofs.HeatOps.Join
public import YMFlow.M2.Proofs.HeatOps.Subst
public import YMFlow.M2.Proofs.HeatOps.Deg
public import YMFlow.M2.Proofs.HeatOps.PerNorm
public import YMFlow.M2.Proofs.HeatOps.PerOps
public import YMFlow.M2.Proofs.HeatOps.TraceErr

/-!
# x.heatops

The operations on heat kernels: trace, join, substitution, symmetrisation, the degree invariants and the
periodisation. The hypothesis l.fluctuation is not used: the periodisation identities take the decay and the
periodisation of `Γ`, `J` from `PerData`.
-/

public section

namespace YMFlow.M2.Proofs.HeatOps

theorem proof : ∀ (N : ℕ), (∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.Fluctuation.Stmt N ε K) → _root_.YMFlow.M2.HeatOps.Stmt N :=
  fun N _ => ⟨trace_clause N, join_clause N, subst_clause N, symBound_clause N, deg_clause N, perNorm_clause N,
    perOps_clause N, traceErr_clause N⟩

end YMFlow.M2.Proofs.HeatOps
