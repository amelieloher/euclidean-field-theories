module

public import SigmaModel.Statements.Count.TerminalAssembly

/-!
# Assembly for p.count.rotation (L7043–L7050, L7094–L7111)

The terminal estimates supply a backward recurrence and a bounded geometric tail.
The geometry at L7110 identifies its target with the shifted rectangle.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SigmaModel

/-- L7043–L7050 and L7110–L7111. The finite-depth and basis estimates have no
dependence on the order of the limits in the subsequent slope proof. -/
theorem assembleCountRotation (hTerminal : CountRotationTerminal.Stmt)
    (hBasis : CountRotationBasis.Stmt) : CountRotation.Stmt := by
  intro n hn φ hφ
  obtain ⟨L₀, h⟩ := hTerminal n hn φ hφ
  refine ⟨L₀, fun L hL hLL hdyadic => ?_⟩
  obtain ⟨P₀, Clog, hP₀, hClog, h⟩ := h L hL hLL hdyadic
  refine ⟨P₀, Clog, hP₀, hClog, fun P Dlog hP hDlog => ?_⟩
  obtain ⟨H₀, hH₀, h⟩ := h P Dlog hP hDlog
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨w, hw, h⟩ := h H hH
  refine ⟨⌈w⌉₊, fun k hk m hm => ?_⟩
  have hkpos : 0 < k := by omega
  have hkw : w ≤ (k : ℝ) := (Nat.le_ceil w).trans (by exact_mod_cast (show ⌈w⌉₊ ≤ k by omega))
  have h5k : w ≤ (5 : ℝ) * k := by linarith
  let D := countComparisonMatrix k m
  have hD : D.det ≠ 0 := countComparisonMatrix_det k m hkpos hm
  have hlong : (Periods.ofSubgroup (Bg.periodLattice D)).Long w :=
    (hBasis n hn 0 1 k m (by decide) hkpos hm).1.mono h5k
  have hlim := h D hD hlong
  apply hlim.congr
  intro β
  let h := L ^ gridTop n L H β
  have hp : 0 < h := pow_pos (by omega) _
  exact (hBasis n hn β h k m hp hkpos hm).2

end SigmaModel
