module

public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.Moment.Bounds
import Phi44.Proofs.S9.Moment.Sequences
import Phi44.Proofs.S9.Moment.LimitDLR

/-! Lemma 9.1, paper lines 2719–2746. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs

theorem gibbsMoments_of (h : DataGibbsIsProbability.Stmt) : GibbsMoments.Stmt := by
  intro g hg Ω hΩ
  obtain ⟨L, hL, hparam⟩ := Moment.compact_parameter_bound Ω hΩ
  refine ⟨2 * Moment.recurrenceConstant g L, ?_, ?_, ?_, ?_⟩
  · intro D hD U V hV ρ η hη
    exact Moment.lattice_bound h hg hL D (fun x => hparam _ (hD.1 x)) hD.2 U V hV ρ η hη
  · intro N _ D hD V
    exact Moment.torus_bound h hg hL N D (fun x => hparam _ (hD.1 x)) hD.2 V
  · intro lam a lamk ak ρk Uk ηk hU hη hρ hlam ha
    obtain ⟨s, γ, hs, hlim, htemp, hmom⟩ :=
      Moment.lattice_subsequence h hg hU hη hρ hlam ha
    have hgibbs := Moment.lattice_gibbs_of_weak h hg (lamk := lamk ∘ s) (ak := ak ∘ s)
      (Uk := Uk ∘ s) (ηk := ηk ∘ s) hlim (fun x => hs.tendsto_atTop.eventually (hU x))
      (hlam.comp hs.tendsto_atTop) (ha.comp hs.tendsto_atTop)
    exact ⟨s, γ, hs, ⟨hgibbs, htemp⟩, hmom⟩
  · intro lam a lamk ak Nk hN hlam ha
    obtain ⟨s, γ, hs, hlim, htemp, hmom⟩ :=
      Moment.torus_subsequence h hg hN hlam ha
    have hgibbs := Moment.torus_gibbs_of_weak h hg (lamk := lamk ∘ s) (ak := ak ∘ s)
      (Nk := Nk ∘ s) hlim (hN.comp hs.tendsto_atTop)
      (hlam.comp hs.tendsto_atTop) (ha.comp hs.tendsto_atTop)
    exact ⟨s, γ, hs, ⟨hgibbs, htemp⟩, hmom⟩

end Phi44.Proofs
