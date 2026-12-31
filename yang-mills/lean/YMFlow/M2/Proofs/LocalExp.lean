module

public import YMFlow.M2.Proofs.LocalExp.Unique
public import YMFlow.M2.Proofs.LocalExp.Remark
public import YMFlow.M2.Proofs.LocalExp.Levels
public import YMFlow.M2.Proofs.LocalExp.Numeric
public import YMFlow.M2.Proofs.LocalExp.Obs
public import YMFlow.M2.Proofs.LocalExp.Cauchy
public import YMFlow.M2.Proofs.LocalExp.Tilde
public import YMFlow.M2.Proofs.LocalExp.Assemble
public import YMFlow.M2.Proofs.LocalExp.Beta
public import YMFlow.M2.Proofs.LocalExp.Step4
public import YMFlow.M2.Proofs.LocalExp.Step6
public import YMFlow.M2.Proofs.LocalExp.Expand
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.Taylor.RL1

/-!
# p.local (Proposition 4.9): assembly

`Unique` is proved from c.exit (`LocalExp/Unique.lean`), `Remark` from the commutant fact
(`LocalExp/Remark.lean`, with the library's `YMFlow.Lib.Misc.commutant`) and the expansion in
`LocalExp/Expand.lean`: Step 1 `Levels`, Step 2 `Step2`, Step 3 `Step3` (with `StepAlg`, `StepNum`, `BackInt`),
Step 4 `Large` (with `Step4`), Step 5 `Assemble`, Step 6 `Step6`.
-/

public section

namespace YMFlow.M2.Proofs.LocalExp

variable {N : ℕ} {ε : ℝ}

/-- p.local from its expansion part and c.exit. -/
theorem of_expansion (K : Construction N ε) (hE : M2.LocalExp.Expansion N ε K)
    (hExit : M2.Exit.Stmt N ε K) : M2.LocalExp.Stmt N ε K :=
  ⟨hE, remark (YMFlow.Lib.Misc.commutant N), unique K hExit⟩

/-- p.local from its hypotheses and the first marginals of the joint laws (M1 `jointLaw_fst`). -/
theorem of_marginal (K : Construction N ε) (hfst : FstMarginal K) (hExit : M2.Exit.Stmt N ε K)
    (hBM : M2.BackstepM.Stmt N ε K) (hBE : M2.BetaExp.Stmt N ε K) (hLC : M2.LocalCoeff.Stmt N ε K)
    (hKm : M2.KmAll.Stmt N ε K) (hSc : M2.ScalingAll.Stmt N ε K) (hTP : M2.TreePolyN.Stmt N)
    (hFZ : M2.FormalZ.Stmt N ε K) (hPt : M2.Perturbative.Stmt N ε K) (hMS : ManySteps.Stmt N ε K)
    (hCov : Covariance.Stmt N ε K) (hTl : Tail.Stmt N ε K) (hSU : Facts.SU.Stmt N)
    (hH : Facts.Haar.ChartStmt N) (hTG : TreeGauge.Stmt N) : M2.LocalExp.Stmt N ε K := by
  obtain ⟨c₁, hc₁⟩ := (hSU K.two_le_N).2.2.2.2.2.1
  obtain ⟨H⟩ := hH.2
  exact of_expansion K (expansion K hfst hBM hBE hLC hKm hSc hTP hFZ hPt hMS hCov hTl hc₁ H hTG) hExit

/-- **p.local** (Proposition 4.9). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Exit.Stmt N ε K) →
    (_root_.YMFlow.M2.BackstepM.Stmt N ε K) → (_root_.YMFlow.M2.BetaExp.Stmt N ε K) →
    (_root_.YMFlow.M2.LocalCoeff.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.M2.ScalingAll.Stmt N ε K) → (_root_.YMFlow.M2.TreePolyN.Stmt N) →
    (_root_.YMFlow.M2.FormalZ.Stmt N ε K) → (_root_.YMFlow.M2.FormalTorus.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.ManySteps.Stmt N ε K) →
    (_root_.YMFlow.Covariance.Stmt N ε K) → (_root_.YMFlow.Tail.Stmt N ε K) → (_root_.YMFlow.Facts.SU.Stmt N) →
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.TreeGauge.Stmt N) → _root_.YMFlow.M2.LocalExp.Stmt N ε K :=
  fun _ _ K hExit hBM hBE hLC hKm hSc hTP hFZ _ hPt hMS hCov hTl hSU hH hTG =>
    of_marginal K (fun Fl m' hm1 => YMFlow.Lib.Taylor.jointLaw_fst Fl m' hm1) hExit hBM hBE hLC hKm hSc hTP hFZ
      hPt hMS hCov hTl hSU hH.2.2 hTG

end YMFlow.M2.Proofs.LocalExp
