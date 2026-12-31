module

public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Proofs.NormEquiv.Coord
public import YMFlow.M2.Proofs.NormEquiv.Forward
public import YMFlow.M2.Proofs.NormEquiv.Reverse

/-!
# x.normequiv (04:61; 12:18-21)

`PartCoord`, `PartSum`, `PartPoly`: `NormEquiv/Coord.lean` (expansion of a multilinear form in the
orthonormal basis). `PartLocal`: `NormEquiv/Forward.lean` (a monomial is the tuple of its variables) and
`NormEquiv/Reverse.lean` (the polynomial `Σ P_k(s) Π X_{s_i}` of kernels vanishing on the tree), with the
dictionary of `NormEquiv/Slots.lean`.
-/

public section

namespace YMFlow.M2.Proofs.NormEquiv

/-- **x.normequiv**. -/
theorem proof : ∀ (N : ℕ), _root_.YMFlow.M2.NormEquiv.Stmt N := fun _ =>
  ⟨partCoord, partSum, partPoly, fun _ _ _ h 𝒴 ν d =>
    ⟨fun f hf hl => partLocal_forward h 𝒴 ν d f hf hl,
      fun P _ hT hP => partLocal_reverse h 𝒴 ν d P hT hP⟩⟩

end YMFlow.M2.Proofs.NormEquiv
