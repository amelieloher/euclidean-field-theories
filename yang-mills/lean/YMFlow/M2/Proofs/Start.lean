module

public import YMFlow.M2.Proofs.Start.EBlock3
public import YMFlow.M2.Proofs.Start.Reading

/-!
# Lemma 4.5 (l.start): the remainders `𝓡_m` are of order `1/2`

The proof (paper 09:419-453) is assembled in the helpers: (e.ktilde) from p.comparison with `q = 0`,
`W_0 = W̃_m`, `u = 1`, `n = 0` and l.gaussaverage (`Start/KTilde`), (e.kdifference) from l.stability
(`Start/KDiff`), the second derivatives at `0` (`Start/Zero2`), the third derivatives at every field
(`Start/Third`, `Start/Loc`) and the integration along the segment (`Start/Norm1`, `Start/Assemble`).
The `E`-block is bounded from its reading on `ℤ⁴` (`Start/Reading`, `Start/EBlock3`).
-/

public section

namespace YMFlow.M2.Proofs.Start

/-- **Lemma 4.5 (l.start).** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Comparison.Stmt N ε K) → (_root_.YMFlow.M2.GaussAverage.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → (_root_.YMFlow.M2.Omission.Stmt N ε K) →
    (_root_.YMFlow.M2.Remainder.Stmt N ε K) → (_root_.YMFlow.Stability.Stmt N ε K) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Normal.Stmt N ε K) → _root_.YMFlow.M2.Start.Stmt N ε K :=
  fun _ _ K hCmp hGA _ _ hRem hSt hFl hHaar hNo =>
    start_of_reading hNo hFl hSt hCmp hGA hRem hHaar.2.2.2.some (reading K)

end YMFlow.M2.Proofs.Start
