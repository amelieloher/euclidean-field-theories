module

public import SigmaModel.Statements.Range.Upper
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! RelaxRadiusSeparation, P2:L6544–6560. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

theorem RelaxRadiusSeparation.proof : RelaxRadiusSeparation.Stmt := by
  intro R A B hA hB s h
  have key : ∀ x, ∀ y ∈ B, s ≤ rangeRadius A x + siteDist x y := by
    intro x y hy
    unfold rangeRadius
    rw [dite_eq_left hA]
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' hA (siteDist x)
    rw [he, Bg.PathGeometry.dist_comm x a]
    exact (h a ha y hy).trans (Bg.PathGeometry.dist_triangle a x y)
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_inf' hB (siteDist x)
    have h2 : rangeRadius B x = siteDist x b := by
      unfold rangeRadius
      rw [dite_eq_left hB, he]
    rw [h2]; exact key x b hb
  · have := key x x hx
    simpa [siteDist] using this

end SigmaModel
