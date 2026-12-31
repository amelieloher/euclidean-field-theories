module

public import SigmaModel.Statements.Loc.Density
public import SigmaModel.Proofs.Reflection.Periods.Gibbs

/-! `LocBareDensity`. The bare weight of L2767 is normalized by the microscopic partition. -/

public section

namespace SigmaModel

theorem LocBareDensity.proof : LocBareDensity.Stmt := by
  intro n hn X g b β q
  have hZ := (PeriodNormalisation.proof n (by omega) β (X.per 0).proj).2.1
  refine ⟨hZ, ?_⟩
  have hg : 0 < X.gibbs β q := Real.exp_pos _
  change X.gibbs β q = periodPartition (X.per 0).proj n β * Real.exp (-X.locAction g b β 0 q)
  simp only [TorusChain.locAction, neg_neg, TorusChain.locDensity, TorusChain.observed]
  rw [Real.exp_log (div_pos hg hZ), mul_comm, div_mul_cancel₀ _ hZ.ne']

end SigmaModel
