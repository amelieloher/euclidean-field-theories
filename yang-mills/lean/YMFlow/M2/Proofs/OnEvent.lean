module

public import YMFlow.Lib.Haar.PJ2
public import YMFlow.M2.Proofs.OnEvent.Near

/-!
# l.onevent (Lemma 9.7, 09:311-379)

The proof is in the helper files (`OnEvent/Near.lean`, `stmt_of`); here the last fact it needs, `AsQ`, is taken from the library.
`BypartsP`, `PolyBridge` and `JensenP` are not used: the formal identities of Step 4 are proved in `OnEvent/Formal.lean`,
`OnEvent/FormalT.lean` and `OnEvent/Hermite.lean`.
-/

public section

namespace YMFlow.M2.Proofs.OnEvent

/-- `(gQ)_e = Q_e(exp(sA))` almost surely where `χ ≠ 0`. -/
private theorem asQ {N : ℕ} {ε : ℝ} (K : Construction N ε) : AsQ K :=
  fun S hc hχ hL hs hbig hδ V es _ hZ hR hcont => YMFlow.Lib.Haar.ae_gQ_prod' S hc hχ hL hs hbig hδ V es hZ hR hcont

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Polynomials.Stmt N ε K) →
    (_root_.YMFlow.M2.BypartsP.Stmt N ε K) → (_root_.YMFlow.M2.GraphsTorus.Stmt N ε K) →
    (_root_.YMFlow.M2.Remainder.Stmt N ε K) → (_root_.YMFlow.M2.PolyBridge.Stmt N) →
    (_root_.YMFlow.M2.Omission.Stmt N ε K) → (_root_.YMFlow.M2.JensenP.Stmt N ε K) →
    (_root_.YMFlow.M2.Vertices.Stmt N ε K) → (_root_.YMFlow.M2.HeatGauss.Stmt N ε K) →
    (_root_.YMFlow.M2.GraphsBound.Stmt N ε K) → (_root_.YMFlow.M2.GaussAverage.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.SmoothEnergy.Stmt N ε K) →
    (_root_.YMFlow.CondLaw.Stmt N ε K) → _root_.YMFlow.M2.OnEvent.Stmt N ε K :=
  fun _ _ K hPoly _ hGT hR _ hO _ hV hHG hGB hGA hFl hSE hCL =>
    stmt_of (asQ K) hPoly hGT hR hO hV hHG hGB hGA hFl hSE hCL

end YMFlow.M2.Proofs.OnEvent
