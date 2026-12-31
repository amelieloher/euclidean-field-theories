module

public import SigmaModel.Statements.Cal.Support
public import SigmaModel.Proofs.Cal.Support.Observation
public import SigmaModel.Proofs.Cal.Support.Level
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Gap.ChainReverse

/-!
# CalReverseStepSupport, P2:L4654,L4891

At every coarse field of the closed support the literal reverse measure of a change of level is a
probability on the closed support of the finer level, and its expectations of bounded continuous
functions are continuous in the coarse field, also up to the zeros of the cutoffs.
-/

public section

namespace SigmaModel

open MeasureTheory
open Compact Stiff Cal Hist CalReverseSupport

theorem CalReverseStepSupport.proof : CalReverseStepSupport.Stmt := by
  intro r _
  refine ⟨1, le_rfl, fun s hs D _ hCI ref i => ?_⟩
  let := (D.steps ref i).order
  intro g K
  let := s.levelNeZero hs ref i.castSucc
  let := s.levelNeZero hs ref i.succ
  obtain ⟨heq, -, hsteps, -⟩ := hCI.2.2.2.2.2.2.1 ref
  obtain ⟨hp, hsm, hstep, -, -, hZ⟩ := hsteps i
  obtain ⟨hg, -, -, -, -, -, -, -, ⟨Sstar, hS⟩, -⟩ := hCI.2.2.2.2.2.2.2.2.1 ref i
  have hG := hCI.2.2.2.2.2.2.2.2.2.2.2.1 ref
  have hvalid : r.t.Valid := (hG i.succ).1.1
  have hτ : 0 < r.t.τ := by
    have ht := hvalid
    unfold Tests.Valid at ht
    exact ht.2.2.2.2.1
  have hT : 0 < r.t.T := by
    have ht := hvalid
    unfold Tests.Valid at ht
    exact ht.2.2.2.2.2.2.2.1
  have hside : 3 ≤ g.coarse := hs.2.2.2.2.2.2.2.2.1 ref (i.val + 1) i.isLt
  have hsmZ := ((HistoryPartitionSmooth.proof_of HistoryInverseSupport.proof
    HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 g.coarse hside g.X g.Y g.TestLabel _ hp hsm).1 ∅
    MeasurableSet.empty).1
  rw [hstep.2.2.2.1] at hsmZ
  let A : HistoryRegularIntegral.RegularData g s.n :=
    { φ := r.φ
      t := r.t
      b := D.b i.val
      U := (D.laws ref).U i.castSucc
      S := (D.laws ref).centres i
      Z := (D.steps ref i).data.Z ∅
      ρ := r.t.τ
      ρ' := r.t.τ / 4
      valid := hvalid
      margin := by linarith
      smoothU := ((hCI.2.2.2.2.2.2.2.1 i.castSucc).1 ref).1.1
      smoothS := GapChainReverse.centres_smooth hτ hS.2.1
      smoothZ := hsmZ
      residual := hstep.2.2.2.2.2.2.2.2.2.2.2.1 }
  have hobs : Observed A (D.steps ref i).data :=
    { admitted := ⟨hs.1, hside, _, _, _, _, hp, hsm⟩
      partition := rfl
      chart_eq := hstep.2.2.2.1
      output_eq := hstep.2.2.2.2.2.1 }
  have hZ0 : ∀ z ∈ (D.steps ref i).data.chart, 0 ≤ (D.steps ref i).data.Z ∅ z := by
    intro z hz
    have hN := HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
      hp.positive.1 hp.positive.2.2.1 hp.positive.2.2.2 g.coarse hside g.X g.Y g.TestLabel _
      hp hsm ∅ MeasurableSet.empty
    exact zero_le_one.trans (hN.2.2.2.2.2 z hz).2.1
  have hchart : levelSupport D r.t ref i.succ ⊆ chart r.t.τ :=
    CalReverseMGF.levelSupport_subset_chart i.succ (hG i.succ).1
  have hE : ∀ V ∈ levelSupport D r.t ref i.succ, Ecut r.t.rate V < 8 * r.t.T := fun V hV =>
    lt_of_le_of_lt (ecut_le_of_mem_levelSupport i.succ (hG i.succ).1 hV) (by linarith)
  have hI : ∀ V ∈ levelSupport D r.t ref i.succ,
      0 < g.regularFactor A.φ A.t A.b A.U A.S A.Z V := by
    intro V hV
    have h := (heq.2.2 i V (hchart hV)).1
    rw [hZ] at h
    exact h
  refine ⟨fun V hV => ⟨isProbabilityMeasure_reverseFine hobs hZ0 (hchart hV) (hI V hV), ?_⟩,
    fun f hf _ => ?_⟩
  · refine reverseFine_compl_eq_zero hobs (hchart hV) (hE V hV) isClosed_closure
      fun z hz => subset_closure ?_
    obtain ⟨hzc, hcut⟩ := of_inWeight_pos _ hz
    have hzc' := hzc
    rw [hstep.2.2.2.1] at hzc'
    refine compactWeight_pos r.t (D.b i.val) ((D.laws ref).U i.castSucc) hzc' fun x => ?_
    exact fun h0 => hcut (Sum.inl x) ((hstep.2.2.2.2.2.2.2.2.1 x z hzc).trans h0)
  · exact continuousOn_integral_reverseFine hobs hZ0 isClosed_closure hchart hE hI f hf

end SigmaModel
