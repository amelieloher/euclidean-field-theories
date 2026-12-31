module

public import SigmaModel.Statements.Gap.LastParts
import SigmaModel.Proofs.Del.FinalHistories.Proof
import SigmaModel.Proofs.Gap.ThreePair.Coupling
import SigmaModel.Proofs.Gap.ThreePair.Terminal
import SigmaModel.Proofs.Gap.TerminalPathLaw.Terminal
import SigmaModel.Proofs.Gap.ChainInitial
import SigmaModel.Proofs.Gap.GradProjected
import SigmaModel.Proofs.Grad.ProjectionOmissions.Removal

/-!
# `GapThreePair` (p.gap.last at three components, Step 1, P2:L6189–6197)

Target: `GapThreePair.Stmt`. Two terminal fields which agree off the disk of radius `10 K` about
`o` are joined by the common history of `DelFinalHistories` (l.del.final). Its bias bound gives
the removal cost. The pair restored by the same history has marginals at most `C_H` times the
compact law of the last level (`terminal_reconstruction`, the form of p.cpt.omit without
omissions), so it is admissible in the disk cost. The estimate itself is `pairCost_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Compact Hist Stiff Grad Del Gap

/-- Two fields which agree off a disk, joined by a common history, P2:L6189–6197. -/
theorem GapThreePair.proof : GapThreePair.Stmt := by
  intro L r hr b₁ hb₁
  obtain ⟨-, -, -, -, ht, -, hCL, -, -, hα, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hCmove, hcDrop, hcPath, -⟩ := hr
  obtain ⟨uMax, hu0, huα, hfin⟩ := DelFinalHistories.proof 3 le_rfl r.t ht r.Cmove r.Pmove
    r.cDrop r.cPath r.α r.s₀ r.t.mesh hCmove hcDrop hcPath hα
    ht.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  refine ⟨uMax, hu0, huα, fun u hu huM => ?_⟩
  obtain ⟨H₀, hH₀, hfin⟩ := hfin u hu huM r.CL hCL.le
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨CH, hCH, hfin⟩ := hfin H hH
  refine ⟨6 * CH, by positivity, ?_⟩
  intro β R hs D hD K hK f hfm hf s i ν o pair h1 h2 h3
  -- the test of the last level
  let := (r.schedule H β R).levelNeZero hs false 0
  obtain ⟨Cf, hCf⟩ := Gap.bounded_of_continuous (gradContinuous_of_smooth hf)
  let : NeZero ((r.schedule H β R).sideAt false ((Fin.last (r.schedule H β R).J :
      Fin ((r.schedule H β R).J+1)) : ℕ)) :=
    (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
  obtain ⟨hFm, hFb⟩ := Gap.projected_bounded hK.1 hK.2.1 hfm hCf i
  -- the terminal step of the chain
  let : LinearOrder (Bond ((r.schedule H β R).sideAt false
      ((Fin.last (r.schedule H β R).J : Fin ((r.schedule H β R).J+1)) : ℕ))) :=
    (D.terminal false).order
  obtain ⟨rp, rs, hterm, hb, hZ⟩ := (hD.1 false).2.2.2
  have hinc := hD.2.2.2.2.2.2.2.2.2
  have hR3 : 3 ≤ (r.schedule H β R).sideAt false
      ((Fin.last (r.schedule H β R).J : Fin ((r.schedule H β R).J+1)) : ℕ) :=
    hs.2.2.2.2.2.2.2.2.1 false _ le_rfl
  have hg := (hD.2.2.2.2.1 false (Fin.last (r.schedule H β R).J)).1
  have hHb : H ≤ (D.terminal false).data.b := by
    rw [hb]
    exact hD.2.2.2.1.2.2.1 _ le_rfl
  have hbH : (D.terminal false).data.b ≤ H + r.CL := by
    rw [hb]
    exact hD.2.2.2.1.2.2.2.2.2
  obtain ⟨κ, hκ, hκv⟩ := hfin _ hR3 (D.terminal false).data
    ((D.laws false).U (Fin.last (r.schedule H β R).J)) r.a₂ r.cut hHb hbH hterm rp rs hinc o
  -- the terminal law and its reconstruction
  have hprob : IsProbabilityMeasure (ν ∅) :=
    (GapTerminalPathLaw.terminal_facts (D := D) hD.1 le_rfl hCmove hcDrop hcPath hR3 hg).1
  have hν : ν ∅ = terminalLaw r.t (D.terminal false).data.b
      ((D.laws false).U (Fin.last (r.schedule H β R).J))
      (fun q => (D.terminal false).data.Z ∅ (spinState q))
      (fun e q => terminalPass r.t.mesh 8 r.a₂ r.cut q e) ∅ := by
    rw [hb, ← hZ]
    rfl
  obtain ⟨hsupp, hmeas, hrec⟩ := GapThreePair.terminal_reconstruction le_rfl hR3 hg hCmove
    hcDrop hcPath rp rs hterm hν
  have hlam : levelOmission (D.laws false) r.t D.b i ∅ = compactLaw r.t
      (D.terminal false).data.b ((D.laws false).U (Fin.last (r.schedule H β R).J)) := by
    rw [hb]
    exact ite_eq_left rfl
  obtain ⟨-, -, -, hundo, -, -⟩ := HistoryNormalisation.proof 3 le_rfl r.Cmove r.Pmove
    r.cDrop r.cPath hCmove hcDrop hcPath _ hR3 _ _ _ (D.terminal false).data rp rs ∅
    MeasurableSet.empty
  have hspin : Measurable fun q : Config ((r.schedule H β R).LevelSite false i) 3 =>
      spinState q := measurable_id.prodMk measurable_const
  have hRm : Measurable (finalRemovalAt (D.terminal false).data (projected K f i) u o) :=
    (GradProjectionOmissions.measurable_historyRemoval (h := (D.terminal false).data) le_rfl
      hCmove hcDrop hcPath hR3 rp rs u o hFm).comp hspin
  -- the estimate
  refine GapThreePair.pairCost_le (n := 3) (ν := ν ∅)
    ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩ hlam h1 h2 (κ := κ) hκ
    (T := fun q γ => (Collection.undo γ (spinState q)).1)
    (hundo.comp ((hspin.comp measurable_fst).prodMk measurable_snd))
    (P := fun q => (D.terminal false).data.π ∅ (spinState q)) hmeas hrec
    (F := projected K f i) (g := finalMean D K f) hFm hFb (fun q => rfl)
    (Rm := finalRemovalAt (D.terminal false).data (projected K f i) u o) hRm
    hCH (A := Compact.neighbourhood {o} (10 * r.t.mesh)) ?_ ?_
  · intro x hx
    obtain ⟨y, hy, h⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, h.trans hb₁.le⟩
  · have ho1 : ∀ᵐ w ∂pair, spinState w.1 ∈ (D.terminal false).data.output :=
      ae_of_ae_map measurable_fst.aemeasurable (h1.symm ▸ hsupp)
    have ho2 : ∀ᵐ w ∂pair, spinState w.2 ∈ (D.terminal false).data.output :=
      ae_of_ae_map measurable_snd.aemeasurable (h2.symm ▸ hsupp)
    filter_upwards [ho1, ho2, h3] with w hw1 hw2 hag
    obtain ⟨-, hagree, hbias⟩ := hκv w.1 w.2 hw1 hw2 hag
    exact ⟨hagree, fun x hx => ⟨(hbias x hx).1,
      (hbias x hx).2 (projected K f i) hFm ⟨_, (norm_nonneg _).trans (hFb x), hFb⟩⟩⟩

end SigmaModel
