module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Proofs.Omission.Diff

/-!
# x.omission (04:18-30)

`Orders` (04:20-28) in `Omission/Orders.lean`, `Omitted` (04:28-30, from M1 Side) in
`Omission/Omitted.lean`, `Difference` (04:30, `S_m - S̄_m` as the average of the omitted terms over the
symmetries) in `Omission/Diff.lean`.
-/

public section

namespace YMFlow.M2.Proofs.Omission

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Side.Stmt N ε K) → _root_.YMFlow.M2.Omission.Stmt N ε K :=
  fun _ _ K hSide => ⟨orders K, omitted K hSide, difference K hSide⟩

end YMFlow.M2.Proofs.Omission
