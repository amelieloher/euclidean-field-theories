module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
public import SigmaModel.Proofs.Hist.ObservationKernel.Input
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.TerminalData.Tests

/-!
# Supports of the compact laws and of the reverse steps, for `CalReferenceSpine` (P2:L4654)

The compact law of a level is carried by its closed support, and a change of level of either
chain sends every field of the closed support into the closed support. The argument follows
`SigmaModel/Proofs/Cal/TiltProjection/Support.lean` of this library, which treats the reference
grid of a valid reference.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReferenceSpine

open Compact Stiff Cal Hist

/-- A compact law is carried by the closure of the set where its weight is positive. -/
theorem compactLaw_closure_compl {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) :
    compactLaw t b U (closure {q | 0 < compactWeight t b U q})ᶜ = 0 := by
  have hm : MeasurableSet (closure {q | 0 < compactWeight t b U q})ᶜ :=
    isClosed_closure.measurableSet.compl
  unfold compactLaw
  rw [withDensity_apply _ hm]
  refine setLIntegral_eq_zero hm fun q hq => ?_
  have h0 : 0 ≤ compactWeight t b U q := by
    unfold compactWeight
    split
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (t.cut.bounds _).1)
    · exact le_rfl
  have h : compactWeight t b U q = 0 :=
    le_antisymm (le_of_not_gt fun h => hq (subset_closure h)) h0
  simp [h]

/-- The residual field lies in the chart and is admissible, whether or not it is normalised. -/
private theorem fine_support {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n) (hσ : 0 < t.σ) :
    ∀ᵐ q ∂g.conditionalFine φ t b U S Z V,
      q ∈ chart t.τ ∧ CalReverseMGF.Admissible (S V) t.σ q := by
  have hchart : MeasurableSet (chart t.τ : Set (Config g.X n)) :=
    CalReverseMGF.measurableSet_chart _
  unfold Grid.conditionalFine
  refine Filter.Eventually.and
    ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hchart)) ?_
  refine CalReverseMGF.ae_withDensity_of_eq_zero _ _
    (CalReverseMGF.measurableSet_admissible _ _) fun q hq => ?_
  obtain ⟨x, hx⟩ := not_forall.mp hq
  have h0 : t.ξ (residualChord q (S V) x) = 0 := by
    unfold Tests.ξ
    refine ite_eq_right fun h => hx ?_
    have h1 : residualChord q (S V) x < 2*t.σ := by
      have h0 : 0 ≤ residualChord q (S V) x := norm_nonneg _
      nlinarith
    exact h1.le
  have h : g.regularIntegrand φ t b U S Z q V = 0 := by
    unfold Grid.regularIntegrand
    rw [Finset.prod_eq_zero (Finset.mem_univ x) h0, mul_zero]
  simp [h]

private theorem ecut_le {s : Schedule} {hs : s.Valid} {D : Chain s hs} {t : Tests} {ref : Bool}
    (i : Fin (s.J+1))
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

/-- The change of level carries every field of the closed support to the closed support, on
either grid. -/
theorem step_support {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (hCI : r.ChainInput D) (ref : Bool) (i : Fin s.J) (V : Level s ref i.succ)
    (hV : V ∈ levelSupport D r.t ref i.succ) :
    letI := (D.steps ref i).order
    ∀ᵐ x ∂((s.grid hs ref i).reverseJoint r.φ r.t (D.b i.val) ((D.laws ref).U i.castSucc)
        ((D.laws ref).centres i) ((D.steps ref i).data.weights ∅) V).map
        (fun z => ((D.steps ref i).data.weights ∅).undo z.1 z.2),
      (x : Level s ref i.castSucc) ∈ levelSupport D r.t ref i.castSucc := by
  let g := s.grid hs ref i
  let := (D.steps ref i).order
  let d := (D.steps ref i).data
  let U : Config g.X s.n → ℝ := (D.laws ref).U i.castSucc
  let v : Config g.Y s.n := V
  let S := (D.laws ref).centres i
  obtain ⟨_, _, hsteps, _⟩ := hCI.2.2.2.2.2.2.1 ref
  obtain ⟨hp, hsmooth, hobs, _, hb, hZ⟩ := hsteps i
  have hG := hCI.2.2.2.2.2.2.2.2.2.2.2.1 ref
  have hg := (hCI.2.2.2.2.2.2.2.2.1 ref i).1
  have ht := (hG i.succ).1.1
  have hT := ht.2.2.2.2.2.2.2.1
  have hσ := ht.2.2.2.2.2.2.2.2.2.2.1
  have hcut := ecut_le i.succ (hG i.succ).1 hV
  have hNorm := HistoryNormalisation.proof s.n hs.1 r.Cmove r.Pmove r.cDrop r.cPath
    hp.positive.1 hp.positive.2.2.1 hp.positive.2.2.2 g.coarse hg.1
    g.X g.Y g.TestLabel d hp hsmooth ∅ MeasurableSet.empty
  have : IsFiniteMeasure (d.weights ∅).reference := hNorm.1
  have hm : Measurable (fun q : Config g.X s.n => (d.weights ∅).joint (q,v)) :=
    (HistoryObservationKernel.measurable_joint (d.weights ∅)
      hNorm.2.2.1).comp measurable_prodMk_right
  let L := g.reverseJoint r.φ r.t (D.b i.val) U S (d.weights ∅) v
  let f : (Config g.X s.n × Config g.Y s.n) × d.Collection → Level s ref i.castSucc :=
    fun z => (d.weights ∅).undo z.1 z.2
  have hf : Measurable f := hNorm.2.2.2.1
  let B : Set (Level s ref i.castSucc) := (levelSupport D r.t ref i.castSucc)ᶜ
  have hB : MeasurableSet B := isClosed_closure.measurableSet.compl
  apply ae_iff.mpr
  change L.map f B = 0
  rw [Measure.map_apply hf hB]
  unfold L Grid.reverseJoint
  rw [Measure.bind_apply (hf hB) hm.aemeasurable]
  refine (lintegral_eq_zero_iff ((Measure.measurable_coe (hf hB)).comp hm)).2 ?_
  filter_upwards [fine_support (g := g) r.φ r.t (D.b i.val) U S (d.weights ∅).Z v hσ]
    with q hq
  unfold HistoryWeights.joint
  have hmk : Measurable (fun γ : d.Collection => ((q,v),γ)) :=
    measurable_const.prodMk measurable_id
  rw [Function.comp_apply, Pi.zero_apply, Measure.map_apply hmk (hf hB)]
  apply ae_iff.mp
  have hDom : (q,v) ∈ d.chart := by
    rw [hobs.2.2.2.1]
    exact hq.1
  have hactive := (hNorm.2.2.2.2.2 (q,v) hDom).2.2.2
  filter_upwards [hactive] with Γ hΓ
  change (d.weights ∅).undo (q,v) Γ ∈ levelSupport D r.t ref i.castSucc
  have hout : (q,v) ∈ d.output := by
    rw [hobs.2.2.2.2.2.1]
    exact ⟨hcut.trans_lt (by linarith), hq.2⟩
  have hin := HistoryInverseSupport.undo_mem_inputSupport hp hsmooth (q,v) hout Γ hΓ
  have hin' : Collection.undo Γ (q,v) ∈ closure {r | 0 < d.inWeight r} := hin
  refine closure_minimal (fun z hz => ?_) (isClosed_closure.preimage continuous_fst) hin'
  apply subset_closure
  have hh := HistoryObservationKernel.inWeight_eq d r.φ r.t U
    hobs.2.2.2.1 hobs.2.2.2.2.2.2.1 hobs.2.2.2.2.2.2.2.2.1
    hobs.2.2.2.2.2.2.2.2.2.1 z
  change 0 < d.inWeight z at hz
  rw [hh, hb] at hz
  have := s.levelNeZero hs ref i.castSucc
  change (0 : ℝ) < compactWeight r.t (D.b i.val) U z.1
  refine lt_of_le_of_ne ?_ fun h => ?_
  · unfold compactWeight
    split
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (r.t.cut.bounds _).1)
    · exact le_rfl
  · rw [← h, zero_mul] at hz
    exact (lt_irrefl _ hz).elim

end SigmaModel.CalReferenceSpine
