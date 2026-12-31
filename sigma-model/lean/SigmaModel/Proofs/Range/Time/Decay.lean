module

public import SigmaModel.Proofs.Range.Time.Centred
public import SigmaModel.Proofs.Range.Time.GapDecay
public import SigmaModel.Proofs.Point.Time.Heat

/-! RelaxHarmonicDecay (P2:L6617–6624).
Apply the scalar gap contraction to each centred harmonic component and sum.
Regularity is the diagonal heat regularity established for Paper 1. -/

public section

open MeasureTheory

namespace SigmaModel

theorem RelaxHarmonicDecay.proof : RelaxHarmonicDecay.Stmt := by
  intro n l hn hl a β ha hβ R μ _ hμ g _ hg
  dsimp only
  have hG := PointTime.model_closed hn hβ hμ
  obtain ⟨hc, hp, hm⟩ := PointTime.diagonal_regular μ hG l (0 : Site R R)
  refine ⟨hc, hp, hm, ?_⟩
  intro s t hs hst
  unfold corrHarmonic
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun I _ =>
    RelaxTime.heat_diagonal_decay_of_gap hG hg (harmonicL2 μ l 0 I)
      (RelaxHarmonicCentred.proof n l hn hl a β ha hβ R μ hμ I) hs hst

end SigmaModel
