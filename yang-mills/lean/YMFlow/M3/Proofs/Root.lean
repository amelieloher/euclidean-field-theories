module

public import YMFlow.M3.Statements.Slope
public import YMFlow.M2.Statements.Flow

/-!
# The root of M3: `51/121` is the two-loop number (11:478-480)

The last conjunct of p.twoloop gives `a_{∞,2} = -(51/121) κ² log b` for every flow of order `q ≥ 2`; with M2's
p.perturbative, the composition `YMFlow.M3.root_of_twoLoop` gives `K.IsTwoLoopNumber (51/121)`.
-/

public section

namespace YMFlow.M3.Proofs.Root

/-- **The root of M3** (11:478-480): `51/121` is the two-loop number of the construction. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M3.TwoLoop.Stmt N ε K) → (_root_.YMFlow.M2.Perturbative.Stmt N ε K) →
    _root_.YMFlow.M3.Root.Stmt N ε K :=
  fun _ _ K hT hP => _root_.YMFlow.M3.root_of_twoLoop K hP (fun q hq Fd => (hT q hq Fd).2)

end YMFlow.M3.Proofs.Root
