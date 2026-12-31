module

public import SigmaModel.Proofs.Obs.EdgeMap.Data
public import SigmaModel.Proofs.Obs.EdgeLift.Average
public import SigmaModel.Proofs.Obs.EdgeMap.Translations

/-! Transport the admissible data across the mirror pair, L6699–L6704. -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

/-- The reflection equivalence on oriented edges. -/
def reflectEdgeEquiv : EdgeOf Lattice ≃ EdgeOf Lattice where
  toFun := swapEdge
  invFun := swapEdge
  left_inv e := by simp [swapEdge, swapAxes_swapAxes]
  right_inv e := by simp [swapEdge, swapAxes_swapAxes]

theorem reflect_edgeKer (β : EdgeCoef) (e f : EdgeOf Lattice) :
    edgeKer β.swap e f = edgeKer β (swapEdge e) (swapEdge f) := by
  simp [edgeKer, EdgeCoef.swap, swapEdge, swapAxes_sub]

/-- The inverse identity is preserved by exchanging the axes. -/
theorem reflect_inverse {β ι : EdgeCoef}
    (h : kerMul (edgeKer β) (edgeKer ι) = kerOne) :
    kerMul (edgeKer β.swap) (edgeKer ι.swap) = kerOne := by
  classical
  funext x y
  have he : kerMul (edgeKer β.swap) (edgeKer ι.swap) x y =
      kerMul (edgeKer β) (edgeKer ι) (swapEdge x) (swapEdge y) := by
    simp only [kerMul, reflect_edgeKer]
    exact reflectEdgeEquiv.tsum_eq
      (fun z : EdgeOf Lattice => edgeKer β (swapEdge x) z * edgeKer ι z (swapEdge y))
  rw [he,h]
  by_cases hxy : x = y
  · subst y; simp [kerOne]
  · have hs : swapEdge x ≠ swapEdge y := reflectEdgeEquiv.injective.ne hxy
    simp [kerOne,hxy,hs]

/-- Swapping a lift preserves all of its hypotheses. -/
theorem lift_swap {β : EdgeCoef} {κ : Lattice → ℝ} {c B : ℝ}
    (h : β.IsLift κ c B) : β.swap.IsLift (fun x => κ (swapAxes x)) c B := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro z i j
    simp only [EdgeCoef.swap]
    have he : swapAxes (-z) = -swapAxes z := by funext i; fin_cases i <;> rfl
    rw [he,h.symm]
  · funext z; rw [ObsEdgeLift.form_swap, h.form]
  · exact ObsEdgeLift.mass_swap h.zero_mode
  · exact ObsEdgeLift.lower_swap h.lower
  · simpa only [show (0:EdgeCoef).swap = 0 from rfl] using ObsEdgeLift.dist_swap h.bound
  · obtain ⟨ι,hi,he⟩ := h.inverse
    exact ⟨ι.swap, by simpa only [show (0:EdgeCoef).swap = 0 from rfl] using
      ObsEdgeLift.dist_swap hi, reflect_inverse he⟩
  · exact (ObsEdgeLift.fixed_iff_turn _).mp
      (ObsEdgeLift.swap_turn ((ObsEdgeLift.fixed_iff_turn β).mpr h.turn))

end SigmaModel.ObsEdgeMap
