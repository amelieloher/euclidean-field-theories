module

public import SigmaModel.Proofs.Cal.BondStep.Restart
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Hist.ObservationKernel.Input
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.TerminalData.Tests

/-!
# Support of one literal observation step in CalBondStep, P2:L4825,L4854.
The cutoff guards and pointwise history law keep the reverse step within the closed support.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalBondStep

open Compact Stiff Cal Hist

private theorem ecut_of_levelSupport {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {ref : Bool} {t : Tests} (i : Fin (s.J+1))
    (hg : letI := s.levelNeZero hs ref i
      CutoffGuards (R := s.sideAt ref i) (n := s.n) t) {V : Level s ref i}
    (hV : V ∈ levelSupport D t ref i) :
    letI := s.levelNeZero hs ref i
    Ecut t.rate V ≤ 3*t.T := by
  let := s.levelNeZero hs ref i
  apply closure_minimal ?_ (HistoryTerminalData.isClosed_Ecut_le t.rate (3*t.T)) hV
  intro q hq
  apply HistoryTerminalData.Ecut_le_of_chi_ne hg
  intro x hx
  change 0 < compactWeight t (D.b i.val) ((D.laws ref).U i) q at hq
  unfold compactWeight at hq
  split at hq
  · rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, mul_zero] at hq
    exact (lt_irrefl _ hq).elim
  · exact (lt_irrefl _ hq).elim

theorem support_step {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (hE : E.Valid r) (i : Fin s.J)
    (V : Level s true i.succ) (hV : V ∈ levelSupport D r.t true i.succ) :
    ∀ᵐ q ∂stepKernel E i V, q ∈ levelSupport D r.t true i.castSucc := by
  let g := s.grid hs true i
  let := (D.steps true i).order
  let d := (D.steps true i).data
  let U : Config g.X s.n → ℝ := (D.laws true).U i.castSucc
  let v : Config g.Y s.n := V
  let S := (D.laws true).centres i
  obtain ⟨hCI, _, _, _, hrev, _, _, _, _, _⟩ := hE
  obtain ⟨hEq, _, hsteps, _⟩ := hCI.2.2.2.2.2.2.1 true
  obtain ⟨hp, hsmooth, hobs, _, hb, hZ⟩ := hsteps i
  have hG := hCI.2.2.2.2.2.2.2.2.2.2.2.1 true
  have hg := (hCI.2.2.2.2.2.2.2.2.1 true i).1
  have ht := (hG i.succ).1.1
  have hT := ht.2.2.2.2.2.2.2.1
  have hσ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hchart := CalReverseMGF.levelSupport_subset_chart i.succ (hG i.succ).1 hV
  have hcut := ecut_of_levelSupport i.succ (hG i.succ).1 hV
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
  refine (lintegral_eq_zero_iff' (((Measure.measurable_coe (hf hB)).comp hm).aemeasurable)).2 ?_
  filter_upwards [hμ.2.1, hμ.2.2] with q hq hadm
  unfold HistoryWeights.joint
  rw [Pi.zero_apply, Function.comp_apply, Measure.map_apply (f := fun Γ : d.Collection => ((q,v),Γ))
    (measurable_const.prodMk measurable_id) (hf hB)]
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
  change 0 < compactWeight r.t (D.b i.val) U z.1
  have hh := HistoryObservationKernel.inWeight_eq d r.φ r.t U
    hobs.2.2.2.1 hobs.2.2.2.2.2.2.1 hobs.2.2.2.2.2.2.2.2.1
    hobs.2.2.2.2.2.2.2.2.2.1 z
  change 0 < d.inWeight z at hz
  rw [hh, hb] at hz
  refine lt_of_le_of_ne ?_ fun h => ?_
  · unfold compactWeight
    split
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (r.t.cut.bounds _).1)
    · exact le_rfl
  · rw [← h, zero_mul] at hz
    exact (lt_irrefl _ hz).elim

end SigmaModel.CalBondStep
