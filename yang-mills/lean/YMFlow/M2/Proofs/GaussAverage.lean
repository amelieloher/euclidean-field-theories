module

public import YMFlow.M2.Proofs.GaussAverage.PartT
public import YMFlow.M2.Proofs.GaussAverage.PartAvg

/-!
# Lemma 9.1 (l.gaussaverage)

(e.gaussaverage) on `ℤ⁴` (`partZ`), on the torus (`partT`), and the order of `B ↦ E[𝓡(JB+Z)]`
(`partAvg`), from x.remainder and Statement 4.9.
-/

public section

namespace YMFlow.M2.Proofs.GaussAverage

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Remainder.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
      _root_.YMFlow.M2.GaussAverage.Stmt N ε K :=
  fun _ _ _ hR hFl => ⟨partZ hR, partT hR, partAvg hR hFl⟩

end YMFlow.M2.Proofs.GaussAverage
