module

public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Proofs.Annulus.CoreAll

/-!
# l.annulus (Lemma B.15): `∂_{log R}F_R = ∫𝔄 + O(R⁻¹(log R)³)`

By l.reduction the derivative is the sum of graphs `redF` up to `O(R^{-k})`, and the fundamental solution fixes the
unit vector (`uniq`), so it suffices to compare `redF` with `∫𝔄_R` for one unit vector (`assemble`). For `R ≥ 32`
(`core32`): the cubic graphs by pieces and moments (l.vertex, x.lineframe), the ghost graphs as lattice sums of
continuum loops (l.kernels), the graphs with `𝒩^χ` by l.insert (`nchi_ghost`). For `2 ≤ R ≤ 32` every graph is
bounded (`small_red`) and `∫𝔄_R = ∫𝔄_1` by scaling (`integral_Aint_eq`). Helpers: `Annulus/*`.
-/

public section

namespace YMFlow.M3.Proofs.Annulus

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Reduction.Stmt N ε K) →
    (_root_.YMFlow.M3.Insert.Stmt N ε K) → (_root_.YMFlow.M3.Kernels.Stmt N ε K) →
    (_root_.YMFlow.M3.Vertex.Stmt N ε K) → (_root_.YMFlow.M3.LineFrame.Stmt N) → (_root_.YMFlow.M3.Ward.Stmt N ε K) →
    _root_.YMFlow.M3.Annulus.Stmt N ε K :=
  fun _ _ _ hR hI _ hV hLF _ => assemble hR uniq (core_all hI hV hLF)

end YMFlow.M3.Proofs.Annulus
