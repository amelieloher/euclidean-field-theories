module

public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Stiff.ClockHistories.Pair

/-!
# `ClockHistories`: the increments of the histories of the systems
P2:L2148–2154, L2452–2457, L2800–2817.

The bound `pair_increment` is applied to the actual grid with itself, to the reference grid with
itself and to the two grids.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel

/-- The increments of the histories of the systems (P2:L2800–2817). -/
theorem ClockHistories.proof : ClockHistories.Stmt := by
  intro d hd φ _
  obtain ⟨v, hv, H⟩ := ClockHistories.pair_increment
  refine ⟨v, hv, fun r _ hS hL hC hc hp P K hP hK => ?_⟩
  obtain ⟨C₀, c₀, b₀, N₀, hC₀, hc₀, hb₀, H⟩ := H d hd r hS hL hC hc hp P K hP hK
  refine ⟨C₀, c₀, b₀, N₀, hC₀, hc₀, hb₀, ?_⟩
  intro Ch ch vh hCh _ hch _ hvh g g' hpair hN b hb k I I' κ _ S S' hcent T T' hsys θ hθ
    W W' hWt hW't hWb hW'b hWZ hW'Z
  obtain ⟨D, hrules⟩ := hsys.rules
  have actual := hrules.actual.2 θ hθ.1 hθ.2
  have reference := hrules.reference.2 θ hθ.1 hθ.2
  have side : ClockHistories.Side r P K b θ D (r.input P g I S) T :=
    { literal := by
        obtain ⟨_, hS⟩ := hcent.actual
        exact ⟨hpair.legal.1, hpair.block.1, rfl, rfl, rfl, hS.2.1⟩
      family := actual.1.1
      paths := fun hpa j => ((actual.1.2.2.1 j).2.2.1 hpa).1
      stage := hsys.actual.stage θ hθ
      incoming := hsys.actual.incoming θ hθ }
  have side' : ClockHistories.Side r P K b θ D (r.input P g' I' S') T' :=
    { literal := by
        obtain ⟨_, hS⟩ := hcent.reference
        exact ⟨hpair.legal.2, hpair.block.2, rfl, rfl, rfl, hS.2.1⟩
      family := reference.1.1
      paths := fun hpa j => ((reference.1.2.2.1 j).2.2.1 hpa).1
      stage := hsys.reference.stage θ hθ
      incoming := hsys.reference.incoming θ hθ }
  have hN' : N₀ ≤ (g'.coarse : ℝ) :=
    hN.trans (by exact_mod_cast show g.coarse ≤ g'.coarse by have := hpair.room.2; omega)
  have bound := H b hb θ D hθ hrules.range
  refine ⟨?_, ?_, ?_⟩
  · exact bound _ _ T T side side hN hN true (fun _ => rfl) hcent.agree.1 actual.2.1
      hsys.energies.1 Ch ch vh hCh hch hvh W W hWt hWt hWb hWZ hWZ
  · exact bound _ _ T' T' side' side' hN' hN' true (fun _ => rfl) hcent.agree.2.1 reference.2.1
      hsys.energies.2.1 Ch ch vh hCh hch hvh W' W' hW't hW't hW'b hW'Z hW'Z
  · exact bound _ _ T T' side side' hN hN' false (fun h => nomatch h) hcent.agree.2.2 actual.2.2
      hsys.energies.2.2 Ch ch vh hCh hch hvh W W' hWt hW't hWb hWZ hW'Z

end SigmaModel
