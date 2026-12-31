module

public import SigmaModel.Statements.Field.Dual
public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality

/-! # PointDualLocality

The exterior locality of the conditional dual at L7508, L7656–L7660 and L8082.
-/

public section

namespace SigmaModel

theorem PointDualLocality.proof : PointDualLocality.Stmt := by
  classical
  intro n t w I _ β s _ _ Q V hV η η' hη
  have hν := Bg.CondLawLocality.proof n t w β Q η η' hη
  have hv : (fun q => V (glue Q q η)) = (fun q => V (glue Q q η')) := by
    funext q
    apply hV
    intro x hx
    by_cases h : x ∈ Q
    · simp [glue, h]
    · have hx' : x ∈ Bg.exteriorNeighbours Q := hx.resolve_left h
      simpa [glue, h] using hη hx'
  unfold pointDual
  rw [hν, hv]

end SigmaModel
