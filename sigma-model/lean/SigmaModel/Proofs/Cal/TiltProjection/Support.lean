module

public import SigmaModel.Defs.Cal.Reference
public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Hist.ObservationKernel.Input
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.TerminalData.Tests

/-!
# `CalTiltProjection`: one reverse step stays in the closed support, P2:L4654
The pointwise support of a change of level, at every coarse field of the closed support, for every
valid reference. No largeness of `H` is used. It is needed to read the recursive prefix law of the
reference again at the finer level. The argument follows the one in
`SigmaModel/Proofs/Cal/ScalarRelative/Support.lean` of this library.
-/

public section

namespace SigmaModel.CalTiltProjection

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Hist
open scoped ENNReal

/-- The reverse kernel of a change of level, between the fields of the two levels. -/
@[expose] def stepKernel {s : Schedule} {hs : s.Valid} {D : Chain s hs} (E : Reference D true)
    (i : Fin s.J) : Kernel (Level s true i.succ) (Level s true i.castSucc) :=
  E.reverse.steps i

private theorem ecut_le {s : Schedule} {hs : s.Valid} {D : Chain s hs} {t : Tests}
    (i : Fin (s.J+1))
    (hg : letI := s.levelNeZero hs true i
      CutoffGuards (R := s.sideAt true i) (n := s.n) t) {V : Level s true i}
    (hV : V ∈ levelSupport D t true i) :
    letI := s.levelNeZero hs true i
    Ecut t.rate V ≤ 3*t.T := by
  let := s.levelNeZero hs true i
  apply closure_minimal ?_ (HistoryTerminalData.isClosed_Ecut_le t.rate (3*t.T)) hV
  intro q hq
  apply HistoryTerminalData.Ecut_le_of_chi_ne hg
  intro x hx
  change 0 < compactWeight t (D.b i.val) ((D.laws true).U i) q at hq
  unfold compactWeight at hq
  split at hq
  · rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, mul_zero] at hq
    exact (lt_irrefl _ hq).elim
  · exact (lt_irrefl _ hq).elim

/-- The change of level carries every field of the closed support to the closed support. -/
theorem stepKernel_support {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (hE : E.Valid r) (i : Fin s.J)
    (V : Level s true i.succ) (hV : V ∈ levelSupport D r.t true i.succ) :
    ∀ᵐ q ∂stepKernel E i V, q ∈ levelSupport D r.t true i.castSucc := by
  let g := s.grid hs true i
  let := (D.steps true i).order
  let d := (D.steps true i).data
  let U : Config g.X s.n → ℝ := (D.laws true).U i.castSucc
  let v : Config g.Y s.n := V
  let S := (D.laws true).centres i
  obtain ⟨hCI, _, _, _, hrev, _⟩ := hE
  obtain ⟨hEq, _, hsteps, _⟩ := hCI.2.2.2.2.2.2.1 true
  obtain ⟨hp, hsmooth, hobs, _, hb, hZ⟩ := hsteps i
  have hG := hCI.2.2.2.2.2.2.2.2.2.2.2.1 true
  have hg := (hCI.2.2.2.2.2.2.2.2.1 true i).1
  have ht := (hG i.succ).1.1
  have hT := ht.2.2.2.2.2.2.2.1
  have hσ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hchart := CalReverseMGF.levelSupport_subset_chart i.succ (hG i.succ).1 hV
  have hcut := ecut_le i.succ (hG i.succ).1 hV
  have hNorm := HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hp.positive.1 hp.positive.2.2.1 hp.positive.2.2.2 g.coarse hg.1
    g.X g.Y g.TestLabel d hp hsmooth ∅ MeasurableSet.empty
  have : IsFiniteMeasure (d.weights ∅).reference := hNorm.1
  have hVreg := (hEq.2.2 i V hchart).1
  have hDom (q : Config g.X s.n) (hq : q ∈ chart r.t.τ) : (q,V) ∈ d.chart := by
    rw [hobs.2.2.2.1]
    exact hq
  have hZnonneg : ∀ q ∈ chart r.t.τ, 0 ≤ (D.laws true).Zstep i (q,V) := by
    intro q hq
    rw [hZ]
    exact zero_le_one.trans ((hNorm.2.2.2.2.2 (q,V) (hDom q hq)).2.1)
  have hμ := CalReverseMGF.residual_facts i V hVreg hZnonneg hσ
  rw [hZ] at hμ
  have hm : Measurable (fun q : Config g.X s.n => (d.weights ∅).joint (q,v)) :=
    (HistoryObservationKernel.measurable_joint (d.weights ∅)
      hNorm.2.2.1).comp measurable_prodMk_right
  let L := g.reverseJoint r.φ r.t (D.b i.val) U S (d.weights ∅) v
  let f : (Config g.X s.n × Config g.Y s.n) × d.Collection → Level s true i.castSucc :=
    fun z => (d.weights ∅).undo z.1 z.2
  have hf : Measurable f := hNorm.2.2.2.1
  have hK : stepKernel E i V = L.map f := by
    unfold stepKernel
    exact hrev.2.1 i V hV
  let B : Set (Level s true i.castSucc) := (levelSupport D r.t true i.castSucc)ᶜ
  have hB : MeasurableSet B := isClosed_closure.measurableSet.compl
  apply ae_iff.mpr
  change stepKernel E i V B = 0
  rw [hK, Measure.map_apply hf hB]
  unfold L Grid.reverseJoint
  rw [Measure.bind_apply (hf hB) hm.aemeasurable]
  refine (lintegral_eq_zero_iff ((Measure.measurable_coe (hf hB)).comp hm)).2 ?_
  filter_upwards [hμ.2.1, hμ.2.2] with q hq hadm
  unfold HistoryWeights.joint
  have hmk : Measurable (fun γ : d.Collection => ((q,v),γ)) :=
    measurable_const.prodMk measurable_id
  rw [Function.comp_apply, Pi.zero_apply, Measure.map_apply hmk (hf hB)]
  apply ae_iff.mp
  have hactive := (hNorm.2.2.2.2.2 (q,V) (hDom q hq)).2.2.2
  filter_upwards [hactive] with Γ hΓ
  change (d.weights ∅).undo (q,V) Γ ∈ levelSupport D r.t true i.castSucc
  have hout : (q,V) ∈ d.output := by
    rw [hobs.2.2.2.2.2.1]
    exact ⟨hcut.trans_lt (by linarith), hadm⟩
  have hin := HistoryInverseSupport.undo_mem_inputSupport hp hsmooth (q,V) hout Γ hΓ
  have hin' : Collection.undo Γ (q,V) ∈ closure {r | 0 < d.inWeight r} := hin
  refine closure_minimal (fun z hz => ?_) (isClosed_closure.preimage continuous_fst) hin'
  apply subset_closure
  have hh := HistoryObservationKernel.inWeight_eq d r.φ r.t U
    hobs.2.2.2.1 hobs.2.2.2.2.2.2.1 hobs.2.2.2.2.2.2.2.2.1
    hobs.2.2.2.2.2.2.2.2.2.1 z
  change 0 < d.inWeight z at hz
  rw [hh, hb] at hz
  have := s.levelNeZero hs true i.castSucc
  change (0 : ℝ) < compactWeight r.t (D.b i.val) U z.1
  refine lt_of_le_of_ne ?_ fun h => ?_
  · unfold compactWeight
    split
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (r.t.cut.bounds _).1)
    · exact le_rfl
  · rw [← h, zero_mul] at hz
    exact (lt_irrefl _ hz).elim

end SigmaModel.CalTiltProjection
