module

public import SigmaModel.Statements.Range.Spectral
import SigmaModel.Proofs.Range.Graph.CutoffResolvent

/-! # RelaxShiftedGraph (P2:L6485–6489) -/

public section

open scoped NNReal

namespace SigmaModel

theorem RelaxShiftedGraph.proof : RelaxShiftedGraph.Stmt := by
  intro ι _ _ _ n μ _ P hP g v _ _ hgv f hf
  obtain ⟨X, hX, hadj⟩ := Bg.HeatCalculus.cutoff_resolvent_generator hP hgv hf
  exact ⟨_, X, rfl, hX, hadj⟩

end SigmaModel
