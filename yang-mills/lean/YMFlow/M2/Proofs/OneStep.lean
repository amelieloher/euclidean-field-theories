module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Proofs.OneStep.AssemblyMain
public import YMFlow.M2.Proofs.OneStep.Small
public import YMFlow.M2.Proofs.OneStep.SmallBeta
public import YMFlow.M2.Proofs.OneStep.StepOne

/-!
# p.onestep (Proposition 4.6): one step of the flow

If the remainders are of order `u`, `1/2 ≤ u ≤ q + 1/2`, then the function (e.onestep) is of order `u + 1/2`. For
`N ≥ 2` (09:456-499): p.comparison, l.gaussaverage and l.torusmoment with the estimates of Step 1 (`stepOneBound`,
from p.perturbative (iii), l.output and x.jetform), of Step 3 (`stepThreeBound`) and of bounded `β_m`
(`smallBetaBound`), put together in `onestep_of_bounds`. For `N ≤ 1` the Lie algebra is zero (`onestep_small`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Comparison.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.GaussAverage.Stmt N ε K) →
    (_root_.YMFlow.M2.QuadForm.Stmt N) → (_root_.YMFlow.M2.Remainder.Stmt N ε K) →
    (_root_.YMFlow.M2.TorusMoment.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.M2.JetForm.Stmt N) → (_root_.YMFlow.M2.Output.Stmt N ε K) →
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) → _root_.YMFlow.M2.OneStep.Stmt N ε K := by
  intro N ε K hComp _ hGA _ _ hTM _ hJ hOut hHaar q Fd u hu huq hR
  by_cases hN : N < 2
  · exact onestep_small hN Fd hu
  · obtain ⟨H⟩ := hHaar.2.2.2
    have hN2 : 2 ≤ N := by omega
    exact onestep_of_bounds hN2 hComp hGA hTM H Fd hu huq hR (stepOneBound hOut.1 hJ.1 Fd H) (stepThreeBound Fd)
      (smallBetaBound hN2 hGA.2.2 Fd hu hR)

end YMFlow.M2.Proofs.OneStep
