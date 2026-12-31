module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Paper.Defs.S11
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.SmoothSeries
import YMFlow.Lib.Torus.Torus04
import YMFlow.Lib.Torus.Torus07

/-!
# l.image (Lemma 11.2): the image of the uniform magnetic field

Part (i) is `part_one` (helpers `Basic`, `Torus`, `PartOne`): the covariance of `q_i` under gauge
transformations and the inversion `x ↦ -x + b e_i` (from Axiom a.average (ii), (iii)) reduces it to
`q_i(U^{(t/b²)}) = 1`, which holds since this element squares to one and is close to `1`.
Part (ii) is `part_two` (helpers `Local`, `Series`, `PartTwo`): `s ↦ W(exp(sY1_e)U^{(t)}) - W(U^{(t)})`
is differentiable and even. No other statement is used.
-/

public section

namespace YMFlow.M2.Proofs.Image

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), _root_.YMFlow.M2.Image.Stmt N ε K := by
  intro N ε K
  obtain ⟨t₀, ht₀, h1⟩ := Lib.Torus.part_one K
  exact ⟨t₀, ht₀, fun X hX t ht => ⟨fun y i => h1 X hX t ht y i,
    fun _ _ W e Y => Lib.Torus.part_two W X t e Y⟩⟩

end YMFlow.M2.Proofs.Image
