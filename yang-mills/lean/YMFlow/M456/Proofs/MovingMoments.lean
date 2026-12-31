module

public import YMFlow.M456.Proofs.MovingMoments.Final
public import YMFlow.M456.Proofs.MovingMoments.Step1
public import YMFlow.Lib.Haar.PK1
public import YMFlow.Lib.Gaussian.PK1
public import YMFlow.Lib.Gaussian.PJ1
public import YMFlow.Lib.Misc.Misc11

/-!
# l.movingmoments (Lemma 13.3, 13:242-298): moments in a common gauge

`Step1` bounds the second moments (13:257), `Final` assembles Steps 2 and 3 and part (ii) (13:262-297). The
remaining inputs are lemmas of the library: the energy `H_m` is smooth (`isSmooth_energyAt`), Wick's formula for
the Gaussian field (`coord_mul4_field`), the leading term of a plaquette function (`formGauss_two`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

/-- **Lemma 13.3 (l.movingmoments)**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M456.Sixth.Stmt N ε K) →
    (_root_.YMFlow.M456.RootComparisons.Stmt N ε K) → (_root_.YMFlow.M456.LinearSolution.Stmt N ε K) →
    (_root_.YMFlow.M456.Filters.Stmt N ε K) → (_root_.YMFlow.M2.HSForm.Stmt N) →
    (_root_.YMFlow.M2.HSSquare.Stmt N) → (_root_.YMFlow.M2.LocalExp.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.Composed.Stmt N ε K) →
    (_root_.YMFlow.Commutant.Stmt N) → (_root_.YMFlow.Side.Stmt N ε K) → (_root_.YMFlow.TreeGauge.Stmt N) →
    (_root_.YMFlow.Hinv.Stmt N ε K) → _root_.YMFlow.M456.MovingMoments.Stmt N ε K :=
  fun _ _ _ h6 hRC hLS hF _ _ hLE _ hCo hCom hSide _ hHinv =>
    stmt_of_facts h6 hRC hLS hF hCo hSide hHinv (fun F m hm => YMFlow.Lib.Haar.isSmooth_energyAt F m hm)
      (step1_of hLE
        (fun _ _ hS hG p hp => YMFlow.Lib.Gaussian.formGauss_two YMFlow.Lib.Misc.momentStmt hS hG p hp)
        hCom h6.1 hHinv)
      (fun _ _ _ _ _ _ hA => YMFlow.Lib.Gaussian.coord_mul4_field YMFlow.Lib.Misc.momentStmt hA)

end YMFlow.M456.Proofs.MovingMoments
