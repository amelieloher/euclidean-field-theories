module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Proofs.Planes.Final

/-!
# l.planes (Lemma B.11): the variation along the planes vanishes at `t²`

The varied kernels `χ_R(𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*)` and `χ_R𝒩̇` have finite support and only a coefficient of `t²`
(l.polygen gives it), so (e.var) at `t²` is `½Σ Σ^{[0]}δ𝒢^{[2]} + Σ δ𝒩^{[2]}𝒴^{[0]}`. `Σ^{[0]}` and `𝒴^{[0]}` are
invariant under the permutations of the axes (the symmetries of `W_{∞,0}`, `W_{∞,1}`, `𝒢_R`, `𝒮_R`), and the averages
of `δ𝒢^{[2]}` and `δ𝒩^{[2]}` over six permutations which carry the plane `{0,1}` to all six coordinate planes vanish.

-/

public section

namespace YMFlow.M3.Proofs.Planes

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M3.Kernels.Stmt N ε K) → (_root_.YMFlow.M3.PolyGen.Stmt N ε K) →
    _root_.YMFlow.M3.Planes.Stmt N ε K := by
  intro N ε K _ hPG q hq Fd X hX H χ hχ G S hF R hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGL, hSL⟩ := hF.1 R hR
  exact planes_core (Fd.Winf 0) (Fd.Winf 1) H X (G R) (S R) (hPG q (by omega) Fd X hX).2.2.2 hχ
    (by linarith) (fun π e e' => hGL.1 π e e') (fun π x x' => hSL.1 π x x')

end YMFlow.M3.Proofs.Planes
