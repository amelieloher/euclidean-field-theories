module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Statements.Linear
import YMFlow.M2.Proofs.FormalTorus.ES.Bound

/-!
# x.formaltorus: the formal averages on a torus against those on `ℤ⁴` (12:167-177)

The exact identity (`PartExact`) is the push-forward of the recursion (e.formalrec) with two covariances along the
projections of the links (`PU`, `TB`) together with the bridge between functions and kernels on the torus (`PB`, `VT`).
The comparison of the coefficients (`PartCoef`) is the anchored norm estimate of the change of the covariance in the
expectations (`FZ`, `ES`); the bound (`PartBound`) follows from the two.
-/

public section

namespace YMFlow.M2.Proofs.FormalTorus

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.FormalZ.Stmt N ε K) → (_root_.YMFlow.M2.GraphsTorus.Stmt N ε K) →
    (_root_.YMFlow.M2.HeatOps.Stmt N) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → _root_.YMFlow.M2.FormalTorus.Stmt N ε K :=
  fun _ _ K _ _ hH hKm hFl =>
    have hE := TB.exact_proof K hH hKm hFl
    have hC := ES.coef_proof K hKm hFl
    ⟨hE, ES.bound_proof K hE hC, hC⟩

end YMFlow.M2.Proofs.FormalTorus
