module

public import YMFlow.M1.Proofs.ManySteps.Final
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Facts

public section

namespace YMFlow.M1.ManySteps

open YMFlow

/-- Statement 8.5 (ManySteps). `Q^k = J^*_{m',i} R^k` with `R^k(e_1..e_k) = Σ_r C(k+r,k) Σ_{e'}
E[P^{k+r}(e,e')[·, Z̃_{e'}]]`, where `Z̃` is the gauge fixed field of Statement 4.15 (`Qpoly`, `Rk`): the
shift expansion (`integral_eval_eq_Rk`), the pull back (`pull_eval`) and `Jexp = E[P(JB + Z)]` over a
realization (`Jexp_eq_integral`) with `P(A + Z) = P(A + Z̃)` almost surely by Statement 4.7
(`gauge_step`) give `𝒥P = Q`. `Q` vanishes on gradients by the truncation lemma and Statement 4.9 (iv)
(`Qpoly_vanishes`); the bounds are Statement 4.17 applied to `R^k` (`scaling_uniform`,
`onorm_pullJ_le`); the semigroup law uses one realization of `Z_{m',i+i'}` split into two independent
blocks (`semigroup_real`). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧ _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧ _root_.YMFlow.Facts.Gauss.RealizeStmt) → (_root_.YMFlow.GradInv.Stmt N) → (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.KmStrip.Stmt N ε K) → (_root_.YMFlow.Uniform.Stmt N ε K) → (_root_.YMFlow.Covariance.Stmt N ε K) → (_root_.YMFlow.Lift.Stmt N ε K) → (_root_.YMFlow.Scaling.Stmt N ε K) → _root_.YMFlow.ManySteps.Stmt N ε K := by
  intro N ε K hG hGI hFl hKm hUn hCov hLift hSc
  obtain ⟨cU, CU, hcU, hCU, hU⟩ := hUn
  obtain ⟨RG, -, hRG⟩ := gamma_row hcU hCU.le (fun m g g' => (hU m).1 g g')
  obtain ⟨cL, CL, hcL, hCL, hLb⟩ := hLift
  obtain ⟨c0, ν0, C0, hc0, hc01, hν0, hKs⟩ := hKm
  obtain ⟨c1, C1, hc1, hFl1⟩ := hFl c0 ν0 hc0 hc01 hν0
  have hI : GradMap K.params := fun m φ hφ =>
    (hFl1 (Kseq K.params m) (hKs m).1).2.2.2.1 φ hφ
  have hb : 1 ≤ K.params.b := by
    have := K.three_le_b
    show 1 ≤ K.b
    omega
  obtain ⟨Ccov, -, hCovS⟩ := hCov
  exact final ⟨hb, hcL, hCL, fun m j e f => (hLb m j).2 e f, hI⟩ hG.1 hGI hRG hCovS hSc

end YMFlow.M1.ManySteps
