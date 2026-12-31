module

public import SigmaModel.Statements.Gap.LastParts
public import SigmaModel.Proofs.Del.StepIncrements.Regular
public import SigmaModel.Proofs.Gap.ChainInitial
public import SigmaModel.Proofs.Compact.Laws.LawGuards
public import SigmaModel.Proofs.Gap.FinalSmooth.HistoryMean

/-!
# `GapFinalSmooth` (P2:L6180, L3499–3503)

The projected test of the last level and its mean over the terminal histories are bounded,
measurable and smooth on the chart. Smoothness of the projected tests of all levels is
`DelStepIncrements.smooth_level`; the terminal history mean is treated by
`GapFinalSmooth.measurable_historyMean`, `norm_historyMean_le` and
`smooth_historyMean_spin`.
-/

public section

open MeasureTheory

namespace SigmaModel

open Compact Hist Stiff Grad Del Gap

/-- p.gap.last, the regularity of the two tests, P2:L6180, L3499–3503. -/
theorem GapFinalSmooth.proof : GapFinalSmooth.Stmt := by
  intro n L r hr
  obtain ⟨b₀, hlevel⟩ := DelStepIncrements.smooth_level hr
  refine ⟨max 1 b₀, le_max_left _ _, fun H hH β R hs D hD K hK => ?_⟩
  intro f hfm hf i F g
  let := (r.schedule H β R).levelNeZero hs false 0
  obtain ⟨C, hC⟩ := Gap.bounded_of_continuous (gradContinuous_of_smooth hf)
  let : NeZero ((r.schedule H β R).sideAt false ((Fin.last (r.schedule H β R).J :
      Fin ((r.schedule H β R).J+1)) : ℕ)) :=
    (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
  -- the projected test of the last level
  obtain ⟨hFm, hFb⟩ := Gap.projected_bounded hK.1 hK.2.1 hfm hC i
  have hFs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart r.t.τ)) :=
    hlevel H β R hs ((le_max_right _ _).trans hH) D hD K hK f hfm hf C hC i
  have hB : ∀ q, ‖F q‖ ≤ max (C + C) 0 := fun q => (hFb q).trans (le_max_left _ _)
  -- the terminal histories
  let : LinearOrder (Bond ((r.schedule H β R).sideAt false
      ((Fin.last (r.schedule H β R).J : Fin ((r.schedule H β R).J+1)) : ℕ))) :=
    (D.terminal false).order
  obtain ⟨rp, rs, hterm, -, -⟩ := (hD.1 false).2.2.2
  have hR3 : 3 ≤ (r.schedule H β R).sideAt false
      ((Fin.last (r.schedule H β R).J : Fin ((r.schedule H β R).J+1)) : ℕ) :=
    hs.2.2.2.2.2.2.2.2.1 false _ le_rfl
  have hgm : Measurable g :=
    (GapFinalSmooth.measurable_historyMean (D.terminal false).data hr.1 hR3 rp rs hFm).comp
      (measurable_id.prodMk measurable_const)
  have hgb : ∀ q, ‖g q‖ ≤ max (C + C) 0 := fun q =>
    GapFinalSmooth.norm_historyMean_le (D.terminal false).data (le_max_right _ _) hB _
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension g) (ambientChart (chart r.t.τ)) :=
    GapFinalSmooth.smooth_historyMean_spin (D.terminal false).data hr.1 hR3 rp rs hFm hB
      (CompactLaws.isOpen_chart r.t.τ) hFs hterm.2.2.1
  exact ⟨⟨max C 0, le_max_right _ _, fun q => (hC q).trans (le_max_left _ _)⟩, hFm, hgm,
    ⟨_, hB⟩, ⟨_, hgb⟩, hFs, hgs⟩

end SigmaModel
