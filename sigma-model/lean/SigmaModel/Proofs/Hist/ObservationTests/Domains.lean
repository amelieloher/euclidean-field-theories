module

public import SigmaModel.Proofs.Hist.ObservationTests.Cutoffs
public import SigmaModel.Proofs.Hist.ObservationTests.StateJets
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Compact.Truncation.Smoothness
public import SigmaModel.Proofs.Reflection.Neighbour.Local

/-!
# Cutoffs, energy and input support of an observation (P2:L1809-1815, L1876-1878)

Target: the facts of `HistoryObservationTests` about the literal domains, cutoffs and
energy. The input support lies in a closed set inside the chart on which the block means
do not vanish, so the input weight is bounded and has a positive integral.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist Filter Set
open SigmaModel.CompactPass SigmaModel.CompactLaws
open scoped Topology

namespace SigmaModel.HistObsTests

/-- The grid, the tests and the margin of the block means (CompactChartMeanMargin). -/
structure Setup (n : ℕ) (g : Grid) (φ : ℝ → ℝ) (t : Tests) : Prop where
  three : 3 ≤ n
  legal : g.Legal
  ten : 10 ≤ g.L
  bump : IsBump φ
  guards : CutoffGuards (R := g.fine) (n := n) t
  mean : ∀ q : Config g.X n, q ∈ chart t.τ → ∀ Y, 3 / 4 < ‖g.mean φ q Y‖

/-- The literal cutoffs of the step data of an observation. -/
@[expose] noncomputable def obsCutoff {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (t : Tests)
    (cm : PassProfile (1 / 4) (1 / 2)) : g.X ⊕ g.Y → State g.X g.Y n → ℝ
  | .inl x, r => t.χ r.1 x
  | .inr Y, r => extendPass (cm.f (1 - ‖g.mean φ r.1 Y‖))
      (t.noiseCut.f (g.noiseChord φ r.1 r.2 Y))

/-- The cutoffs as functions of the ambient spins. -/
@[expose] noncomputable def ambCutoff {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (t : Tests)
    (cm : PassProfile (1 / 4) (1 / 2)) : g.X ⊕ g.Y → Joint g n → ℝ
  | .inl x => fineCut t x
  | .inr Y => noiseCutoff φ t cm Y

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {t : Tests} {cm : PassProfile (1 / 4) (1 / 2)}

theorem obsCutoff_read (z : g.X ⊕ g.Y) (w : Joint g n) (hw : ∀ i, w i ≠ 0) :
    obsCutoff g φ t cm z (splitState fun i => unitSpin (w i) (hw i)) =
      ambCutoff g φ t cm z w := by
  cases z with
  | inl x => exact fineCut_read t x w hw
  | inr Y => exact noiseCutoff_read φ t cm Y w hw

theorem ambCutoff_smooth (ht : t.Valid) (z : g.X ⊕ g.Y) (w : Joint g n)
    (hw : ∀ i, w i ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (ambCutoff g φ t cm z) w := by
  cases z with
  | inl x => exact fineCut_smooth t ht.2.2.2.2.2.2.2.2.2.2.2.1 x w hw
  | inr Y => exact noiseCutoff_smooth φ t ht.2.2.2.2.2.2.1 cm Y w hw

theorem obsCutoff_smoothOn (ht : t.Valid) (z : g.X ⊕ g.Y) :
    SmoothOn (obsCutoff (n := n) g φ t cm z) univ :=
  smoothOn_of_read _ _ (obsCutoff_read z) univ fun w hw => ambCutoff_smooth ht z w hw.1

theorem obsCutoff_continuous (ht : t.Valid) (z : g.X ⊕ g.Y) :
    Continuous (obsCutoff (n := n) g φ t cm z) :=
  continuousOn_univ.mp (continuousOn_of_smoothOn (obsCutoff_smoothOn ht z))

theorem obsCutoff_bounds (z : g.X ⊕ g.Y) (r : State g.X g.Y n) :
    0 ≤ obsCutoff g φ t cm z r ∧ obsCutoff g φ t cm z r ≤ 1 := by
  cases z with
  | inl x => exact t.cut.bounds _
  | inr Y =>
    obtain ⟨h1, h2⟩ := cm.bounds (1 - ‖g.mean φ r.1 Y‖)
    obtain ⟨h3, h4⟩ := t.noiseCut.bounds (g.noiseChord φ r.1 r.2 Y)
    simp only [obsCutoff, extendPass]
    constructor
    · nlinarith
    · nlinarith

/-- A small truncated energy puts a configuration in the chart. -/
theorem chart_of_ecut {R : ℕ} [NeZero R] (hτ : 0 < t.τ) (h8 : 8 * t.T < t.τ ^ Compact.p)
    {q : Config (Site R R) n} (hq : Ecut t.rate q < 8 * t.T) :
    q ∈ chart t.τ := by
  intro e
  by_contra! he
  have hpow := Real.rpow_le_rpow hτ.le he (by norm_num [Compact.p] : 0 ≤ Compact.p)
  have := chord_rpow_le_ecut t.rate q e
  linarith

/-- Nonzero cutoffs at all sites bound the truncated energy. -/
theorem ecut_le_of_cut {R : ℕ} [NeZero R] (hG : CutoffGuards (R := R) (n := n) t)
    {q : Config (Site R R) n} (hq : ∀ x, t.χ q x ≠ 0) : Ecut t.rate q ≤ 3 * t.T := by
  have hT : 0 < t.T := hG.1.2.2.2.2.2.2.2.1
  have : Nonempty (Site R R) := ⟨0⟩
  refine ciSup_le fun x => ?_
  have h2 : t.Ezero q x / t.T < 2 := by
    by_contra! h
    exact hq x (t.cut.zero _ h)
  rw [div_lt_iff₀ hT] at h2
  linarith [(hG.2.2 q x).2]

/-- A small truncated energy gives the value one of the cutoffs. -/
theorem cut_eq_one {R : ℕ} [NeZero R] (hG : CutoffGuards (R := R) (n := n) t)
    {q : Config (Site R R) n} (hq : Ecut t.rate q < t.T / 2) (x : Site R R) :
    t.χ q x = 1 := by
  have hT : 0 < t.T := hG.1.2.2.2.2.2.2.2.1
  apply t.cut.one
  rw [div_le_iff₀ hT]
  have h1 : weightedEnergy t.rate q x ≤ Ecut t.rate q :=
    le_ciSup (Finite.bddAbove_range _) x
  linarith [(hG.2.2 q x).1]

theorem noiseCutoff_of_mean {r : State g.X g.Y n} {Y : g.Y}
    (h : 3 / 4 < ‖g.mean φ r.1 Y‖) :
    obsCutoff g φ t cm (.inr Y) r = t.noiseCut.f (g.noiseChord φ r.1 r.2 Y) := by
  have h1 : cm.f (1 - ‖g.mean φ r.1 Y‖) = 1 := cm.one _ (by linarith)
  simp only [obsCutoff, h1]
  simp [extendPass]

theorem continuous_mean (Y : g.Y) :
    Continuous (fun r : State g.X g.Y n => g.mean φ r.1 Y) :=
  continuous_finsetSum _ fun x _ => (continuous_const (y := g.Q φ Y x)).smul
    (continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst))

theorem measurable_noiseChord (Y : g.Y) :
    Measurable (fun r : State g.X g.Y n => g.noiseChord φ r.1 r.2 Y) := by
  have hm := (continuous_mean (n := n) (φ := φ) Y).measurable
  have hv : Measurable (fun r : State g.X g.Y n => (r.2 Y : Amb n)) :=
    (continuous_subtype_val.comp ((continuous_apply Y).comp continuous_snd)).measurable
  unfold Grid.noiseChord hat
  exact (hv.sub (hm.norm.inv.smul hm)).norm

theorem continuousOn_noiseChord (Y : g.Y) :
    ContinuousOn (fun r : State g.X g.Y n => g.noiseChord φ r.1 r.2 Y)
      {r | g.mean φ r.1 Y ≠ 0} := by
  have hm := (continuous_mean (n := n) (φ := φ) Y).continuousOn
    (s := {r : State g.X g.Y n | g.mean φ r.1 Y ≠ 0})
  have hv : Continuous (fun r : State g.X g.Y n => (r.2 Y : Amb n)) :=
    continuous_subtype_val.comp ((continuous_apply Y).comp continuous_snd)
  unfold Grid.noiseChord hat
  exact (hv.continuousOn.sub
    ((hm.norm.inv₀ fun r hr => norm_ne_zero_iff.mpr hr).smul hm)).norm

/-- The closed set which contains the input support. -/
@[expose] def inputSet (g : Grid) (φ : ℝ → ℝ) (t : Tests) : Set (State g.X g.Y n) :=
  {r | ∀ x, weightedEnergy t.rate r.1 x ≤ 3 * t.T} ∩
    ({r | ∀ Y, 3 / 4 ≤ ‖g.mean φ r.1 Y‖} ∩
      {r | ∀ Y, g.noiseChord φ r.1 r.2 Y ≤ 2 * t.ν₀})

theorem isClosed_inputSet : IsClosed (inputSet (n := n) g φ t) := by
  have hE : IsClosed {r : State g.X g.Y n | ∀ x, weightedEnergy t.rate r.1 x ≤ 3 * t.T} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le ((continuous_weightedEnergy t.rate x).comp continuous_fst) continuous_const
  have hM : IsClosed {r : State g.X g.Y n | ∀ Y, 3 / 4 ≤ ‖g.mean φ r.1 Y‖} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun Y => isClosed_le continuous_const (continuous_mean Y).norm
  have he : inputSet (n := n) g φ t =
      {r | ∀ x, weightedEnergy t.rate r.1 x ≤ 3 * t.T} ∩
        ⋂ Y, ({r | ∀ Y, 3 / 4 ≤ ‖g.mean φ r.1 Y‖} ∩
          (fun r : State g.X g.Y n => g.noiseChord φ r.1 r.2 Y) ⁻¹' Iic (2 * t.ν₀)) ∩
        {r | ∀ Y, 3 / 4 ≤ ‖g.mean φ r.1 Y‖} := by
    ext r
    simp only [inputSet, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun Y => ⟨⟨h2, h3 Y⟩, h2⟩⟩
    · rintro ⟨h1, h2⟩
      have h0 : Nonempty g.Y := ⟨0⟩
      obtain ⟨Y0⟩ := h0
      exact ⟨h1, (h2 Y0).2, fun Y => (h2 Y).1.2⟩
  rw [he]
  refine hE.inter (isClosed_iInter fun Y => IsClosed.inter ?_ hM)
  refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hM isClosed_Iic
  refine (continuousOn_noiseChord Y).mono fun r hr => ?_
  intro h0
  have := hr Y
  rw [h0, norm_zero] at this
  norm_num at this

theorem ecut_of_mem_inputSet {r : State g.X g.Y n} (hr : r ∈ inputSet g φ t) :
    Ecut t.rate r.1 ≤ 3 * t.T := by
  have : Nonempty (Site g.fine g.fine) := ⟨0⟩
  exact ciSup_le hr.1

theorem Setup.chart_of_mem_inputSet (s : Setup n g φ t) {r : State g.X g.Y n}
    (hr : r ∈ inputSet g φ t) : r.1 ∈ chart t.τ := by
  have hv := s.guards.1
  have hT : 0 < t.T := hv.2.2.2.2.2.2.2.1
  exact chart_of_ecut hv.2.2.2.2.1 s.guards.2.1
    ((ecut_of_mem_inputSet hr).trans_lt (by linarith))

/-- A state of the chart with nonzero cutoffs lies in the closed set. -/
theorem Setup.mem_inputSet (s : Setup n g φ t) {r : State g.X g.Y n}
    (hr : r.1 ∈ chart t.τ) (hc : ∀ z, obsCutoff g φ t cm z r ≠ 0) : r ∈ inputSet g φ t := by
  have hE := ecut_le_of_cut s.guards (q := r.1) fun x => hc (.inl x)
  refine ⟨fun x => (le_ciSup (Finite.bddAbove_range _) x).trans hE,
    fun Y => (s.mean r.1 hr Y).le, fun Y => ?_⟩
  by_contra! h
  refine hc (.inr Y) ?_
  rw [noiseCutoff_of_mean (s.mean r.1 hr Y)]
  exact t.noiseCut.zero _ h.le

section Energy

variable (U : Config g.X n → ℝ)
  (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension U) (ambientChart (chart t.τ)))

include hU in
theorem continuousOn_U : ContinuousOn U (chart t.τ) := by
  have hc : Continuous (fun q : Config g.X n => fun x => (q x : Amb n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  refine (hU.continuousOn.comp hc.continuousOn fun q hq =>
    CompactLocalCentres.ambientChart_coe _ q hq).congr fun q _ => ?_
  rw [Function.comp_apply, CompactLocalCentres.normalizedExtension_coe]

variable (e : State g.X g.Y n → ℝ)
  (hin : ∀ r : State g.X g.Y n, r.1 ∈ chart t.τ → e r = g.Aincoming φ t U r)
  (hout : ∀ r : State g.X g.Y n, r.1 ∉ chart t.τ → e r = 0)

include hU hin hout in
theorem measurable_energy : Measurable e := by
  classical
  have hC : MeasurableSet (chart t.τ : Set (Config g.X n)) := (isOpen_chart t.τ).measurableSet
  have h1 : Measurable (fun q : Config g.X n => if q ∈ chart t.τ then U q else 0) :=
    (continuousOn_U U hU).measurable_piecewise continuousOn_const hC
  have hW : Measurable (fun r : State g.X g.Y n => g.Wzero φ r.1 r.2) :=
    Finset.measurable_sum _ fun Y _ => ((measurable_noiseChord Y).pow_const 2).div_const 2
  have hN : Measurable (fun r : State g.X g.Y n => g.Nzero φ t r.1 r.2) := by
    refine (Finset.measurable_sum _ fun Y _ => ?_).const_mul t.ζ
    exact (continuous_penalty t.penProfile _).measurable.comp (measurable_noiseChord Y)
  have h2 : Measurable (fun r : State g.X g.Y n =>
      t.V r.1 + g.Wzero φ r.1 r.2 + g.Nzero φ t r.1 r.2) :=
    (((continuous_V t).measurable.comp measurable_fst).add hW).add hN
  have h3 : Measurable (fun r : State g.X g.Y n =>
      (if r.1 ∈ chart t.τ then U r.1 else 0) +
        if r.1 ∈ chart t.τ then t.V r.1 + g.Wzero φ r.1 r.2 + g.Nzero φ t r.1 r.2 else 0) :=
    (h1.comp measurable_fst).add (Measurable.ite (measurable_fst hC) h2 measurable_const)
  convert h3 using 1
  funext r
  by_cases hr : r.1 ∈ chart t.τ
  · rw [hin r hr, ite_eq_left hr, ite_eq_left hr, Grid.Aincoming]
    ring
  · rw [hout r hr, ite_eq_right hr, ite_eq_right hr, add_zero]

include hU hin in
theorem continuousOn_energy (s : Setup n g φ t) : ContinuousOn e (inputSet g φ t) := by
  have hm : ∀ r ∈ inputSet (n := n) g φ t, ∀ Y, g.mean φ r.1 Y ≠ 0 := by
    intro r hr Y h0
    have := hr.2.1 Y
    rw [h0, norm_zero] at this
    norm_num at this
  have hn (Y : g.Y) : ContinuousOn
      (fun r : State g.X g.Y n => g.noiseChord φ r.1 r.2 Y) (inputSet g φ t) :=
    (continuousOn_noiseChord Y).mono fun r hr => hm r hr Y
  have h1 : ContinuousOn (fun r : State g.X g.Y n => U r.1) (inputSet g φ t) :=
    (continuousOn_U U hU).comp continuous_fst.continuousOn
      fun r hr => s.chart_of_mem_inputSet hr
  have h2 : ContinuousOn (fun r : State g.X g.Y n => t.V r.1) (inputSet g φ t) :=
    ((continuous_V t).comp continuous_fst).continuousOn
  have h3 : ContinuousOn (fun r : State g.X g.Y n => g.Wzero φ r.1 r.2) (inputSet g φ t) :=
    continuousOn_finsetSum _ fun Y _ => ((hn Y).pow 2).div_const 2
  have h4 : ContinuousOn (fun r : State g.X g.Y n => g.Nzero φ t r.1 r.2) (inputSet g φ t) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun Y _ => ?_)
    exact (continuous_penalty t.penProfile _).comp_continuousOn (hn Y)
  exact (((h1.add h2).add h3).add h4).congr fun r hr =>
    hin r (s.chart_of_mem_inputSet hr)

include hU hin in
theorem smoothOn_energy (s : Setup n g φ t) : SmoothOn e {r | r.1 ∈ chart t.τ} := by
  have hv := s.guards.1
  have hδ : 0 < t.δ := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh : 0 < t.h := hv.1
  have hfine : 3 ≤ g.fine := by
    obtain ⟨h1, h2, h3, -⟩ := s.legal
    nlinarith
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hne, hc⟩ := hw
  have hq : fineRead w ∈ ambientChart (chart t.τ) := ⟨fun x => hne (.inl x), hc⟩
  let F : Joint g n → ℝ := fun v =>
    normalizedExtension U (fineRead v) +
      normalizedExtension (t.V : Config g.X n → ℝ) (fineRead v) +
      (∑ Y, ‖coarseSpin v Y - hat (ambientMean φ (fineSpin v) Y)‖ ^ 2 / 2) +
      t.ζ * ∑ Y, t.B (t.h * t.δ) ‖coarseSpin v Y - hat (ambientMean φ (fineSpin v) Y)‖
  have hF : ContDiffAt ℝ (↑(⊤ : ENat)) F w := by
    have hread : ContDiffAt ℝ (↑(⊤ : ENat)) (fineRead (g := g) (n := n)) w :=
      (contDiff_pi.mpr fun x =>
        contDiff_apply ℝ (Amb n) (Sum.inl x : g.X ⊕ g.Y)).contDiffAt
    have hUo := CompactLocalCentres.isOpen_ambientChart _
      (CompactLocalCentres.isOpen_chart (n := n) (R := g.fine) t.τ)
    have h1 : ContDiffAt ℝ (↑(⊤ : ENat)) (fun v => normalizedExtension U (fineRead v)) w :=
      (hU.contDiffAt (hUo.mem_nhds hq)).comp w hread
    have h2 : ContDiffAt ℝ (↑(⊤ : ENat))
        (fun v => normalizedExtension (t.V : Config g.X n → ℝ) (fineRead v)) w := by
      have h := ((CompactTestSmoothness.proof t hv).2 g.fine n hfine s.three).1
      have ho := CompactLocalCentres.isOpen_ambientChart (n := n) (X := g.X) univ isOpen_univ
      exact (h.contDiffAt (ho.mem_nhds ⟨hq.1, mem_univ _⟩)).comp w hread
    have hm (Y : g.Y) : ambientMean φ (fineSpin w) Y ≠ 0 := by
      have h := s.mean _ hc Y
      intro h0
      change 3 / 4 < ‖ambientMean φ (fineSpin w) Y‖ at h
      rw [h0, norm_zero] at h
      norm_num at h
    have hd (Y : g.Y) : ContDiffAt ℝ (↑(⊤ : ENat))
        (fun v => coarseSpin v Y - hat (ambientMean φ (fineSpin v) Y)) w :=
      (coarseSpin_at hne Y).sub
        ((hat_at (hm Y)).comp (f := fun v : Joint g n => ambientMean φ (fineSpin v) Y)
          (g := @hat n) w (ambientMean_smooth φ fineSpin w (fineSpin_at hne) Y))
    refine ((h1.add h2).add ?_).add (contDiffAt_const.mul ?_)
    · exact ContDiffAt.sum fun Y _ => ((hd Y).norm_sq ℝ).div_const 2
    · exact ContDiffAt.sum fun Y _ =>
        (penalty_norm_smooth t (mul_pos hh hδ) n).contDiffAt.comp w (hd Y)
  refine hF.congr_of_eventuallyEq ?_
  have ho := CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart (n := n) (R := g.fine) t.τ)
  have hread : Continuous (fineRead (g := g) (n := n)) :=
    continuous_pi fun x => continuous_apply (Sum.inl x : g.X ⊕ g.Y)
  filter_upwards [nonzero_nhds hne, (ho.preimage hread).mem_nhds hq] with v hv1 hv2
  obtain ⟨hv3, hv4⟩ := hv2
  have hV : normalizedExtension (t.V : Config g.X n → ℝ) (fineRead v) =
      t.V (fun x => unitSpin (fineRead v x) (hv3 x)) := by
    rw [normalizedExtension, dite_eq_left hv3]
  have hU' : normalizedExtension U (fineRead v) =
      U (fun x => unitSpin (fineRead v x) (hv3 x)) := by
    rw [normalizedExtension, dite_eq_left hv3]
  rw [normalizedExtension, dite_eq_left hv1, Function.comp_apply, hin _ (by exact hv4)]
  simp only [F, hV, hU']
  rfl

end Energy

end SigmaModel.HistObsTests
