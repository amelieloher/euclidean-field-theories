module

public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Ward.RL2
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.OneStep.OneStep07
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.SUChart.SUChart10
public import YMFlow.Lib.Ward.PK4

/-!
# x.joint, helper: clause (2), `Q'𝒟_f = 𝒟_c(·|_{ℤ⁴})`

The products converge (`𝒟_f` has finite columns, `restrZ` finite rows). At each `t` near `0`,
`Σ_e Q'(t)(f,e)𝒟_f(t)(e,x)` is `Q'` of the covariant gradient of `1_x u_β` (`YMFlow.Lib.Resolvent.sum_qMat_Dm`), which is the coarse
covariant gradient of its restriction (`YMFlow.Lib.Resolvent.fderiv_Lq_gD`); the Taylor coefficients follow (`mul_eq_tcM_at`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open scoped Topology
open Filter YMFlow YMFlow.Lib.Taylor
open YMFlow.Lib.Ward (QSp contDiffAt_qEntry eventually_differentiableAt_Lq eventually_hq mul_eq_tcM_at qDir qMat qMat_tcM qPt)

variable {N : ℕ} {ε : ℝ}

/-- **Clause (2).** -/
theorem clause2 (K : Construction N ε) (X : Lie N) (hX : ‖X‖ = 1) :
    (QprimeKer K X).MulSummable (Dker0 (fineX K.b X)) ∧ (Dker0 X).MulSummable (M3.Joint.restrZ K.b) ∧
      (QprimeKer K X).mul (Dker0 (fineX K.b X)) = (Dker0 X).mul (M3.Joint.restrZ K.b) := by
  have hb : K.b ≠ 0 := by have := K.three_le_b; omega
  refine ⟨YMFlow.Lib.Taylor.Dker0_mulSummable_left _ _, ?_, YMFlow.Lib.Resolvent.clause2_eq K X hX⟩
  intro a b f x α β
  have hfin : (coarseZ K.b ⁻¹' {x}).Finite :=
    (Set.finite_singleton x).preimage (YMFlow.Lib.Misc.coarseZ_injective hb).injOn
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun y hy => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hy
  simp only [M3.Joint.restrZ]
  rw [if_neg fun h => hy h.2.symm]
  simp

end YMFlow.M3.Proofs.Joint
