module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Hist.OmissionAssembly
import SigmaModel.Proofs.Compact.Laws.WeightSupport
import SigmaModel.Proofs.Compact.Transfer.Reserved
import SigmaModel.Proofs.Gap.ChainReverse
import SigmaModel.Proofs.Gap.GradCosts
import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryInitialKernel
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
import SigmaModel.Proofs.Hist.ObservationKernel.Tools
import SigmaModel.Proofs.Hist.Omission.Closed.HistorySiteOmission
import SigmaModel.Proofs.Hist.RunLaw.Proof

/-!
# Mass of the level laws with omitted cutoffs, towards `CalOmissionMass`

P2:L4628–4630 and p.cpt.omit (P2:L1893–1914). The law of the chain at every level, with any set
of its spin cutoffs replaced by the failure indicators, has mass at most one: at level zero by
p.cpt.omit at the initial step, at a later level by p.cpt.omit at the observation step before it,
in both cases with the test function one.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

namespace CalOmissionMass

/-- The omission bound with the test function one. -/
private theorem joint_mass_le_one {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    {d : StepData X Y (Site R R) J n} {ν : Measure (State X Y n × d.Collection)}
    {μ : Measure (Config X n)} {c : ℝ} {m : ℕ} (hc : 0 ≤ c) (hb : 0 ≤ d.b)
    (h : OmissionBounds d ν μ c m) (hrun : ∀ F, IsProbabilityMeasure (d.runLaw F)) :
    ν Set.univ ≤ 1 := by
  have h1 := h.1 (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, measure_univ, ciSup_const, mul_one] at h1
  refine h1.trans (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
  have := mul_nonneg (mul_nonneg hc hb) (Nat.cast_nonneg (α := ℝ) m)
  linarith

/-- A kernel which is a probability almost everywhere keeps the total mass. -/
private theorem bind_mass {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {κ : α → Measure β} (hκ : AEMeasurable κ ρ)
    (h : ∀ᵐ a ∂ρ, IsProbabilityMeasure (κ a)) : ρ.bind κ Set.univ = ρ Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ hκ,
    lintegral_congr_ae (g := fun _ => 1) (h.mono fun a ha => ha.measure_univ), lintegral_one]

private theorem ae_chart {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (D : Finset (Site R R)) :
    ∀ᵐ q ∂omittedLaw t b U D, q ∈ chart t.τ := by
  have hm : MeasurableSet (chart t.τ : Set (Config (Site R R) n)) :=
    (CompactLaws.isOpen_chart _).measurableSet
  change omittedLaw t b U D (chart t.τ)ᶜ = 0
  unfold omittedLaw
  rw [withDensity_apply _ hm.compl]
  refine (setLIntegral_congr_fun hm.compl fun q hq => ?_).trans lintegral_zero
  unfold omittedWeight
  rw [ite_eq_right fun h => hq h.1, zero_div, ENNReal.ofReal_zero]

/-- Level zero, P2:L1895–1899 at `i = -1`. -/
private theorem initial_mass {n : ℕ} (hn : 3 ≤ n) (t : Tests) (ht : t.Valid)
    (hres : ∀ u ≥ t.ε, 0 < t.B t.δ u) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      CutoffGuards (R := R) (n := n) t →
    ∀ d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → InitialStep d t →
    ∀ E : Finset (Site R R),
      omittedLaw t d.b (initialEnergy d.b fun q => d.Z ∅ (spinState q)) E Set.univ ≤ 1 := by
  obtain ⟨c, b₀, hc, hb₀, hom⟩ := historyInitialOmissionAssembly HistoryInitialKernel.proof
    HistorySiteOmission.proof CompactReservedBonds.proof n hn t ht hres C P c₀ cPath hC hc₀ hcPath
  refine ⟨b₀, hb₀, ?_⟩
  intro R hR _ _ hg d hb hd hs hstep E
  obtain ⟨n1, -, n3, -, -, n6⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath
    R hR _ _ _ d hd hs ∅ MeasurableSet.empty
  have := n1
  have hchart : d.chart = Set.univ := hstep.2.2.1
  set μ := omittedLaw t d.b (initialEnergy d.b fun q => d.Z ∅ (spinState q)) E
  have hjoint : Measurable (fun q : Config (Site R R) n => (d.weights ∅).joint (spinState q)) :=
    (HistoryObservationKernel.measurable_joint _ n3).comp GapChainReverse.measurable_spinState
  have hprob (q : Config (Site R R) n) :
      IsProbabilityMeasure ((d.weights ∅).joint (spinState q)) := by
    have h : IsProbabilityMeasure ((d.weights ∅).law (spinState q)) :=
      (n6 (spinState q) (hchart ▸ Set.mem_univ _)).2.2.1
    exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr h
  rw [← bind_mass hjoint.aemeasurable (.of_forall hprob)]
  exact joint_mass_le_one hc.le (zero_le_one.trans (hb₀.trans hb)) (hom R hR hg d hb hd hs hstep E)
    fun F => (HistoryRunLaw.proof n hn C P c₀ cPath hC hc₀ hcPath R hR _ _ _ d hd hs F).1

/-- The output level of an observation step, P2:L1895–1899 at `0 ≤ i < J`. -/
private theorem observation_mass {n : ℕ} (hn : 3 ≤ n) (t : Tests) (ht : t.Valid)
    (hres : ∀ u ≥ t.ε, 0 < t.B t.δ u) {φ : ℝ → ℝ} (hφ : IsBump φ) (C : ℝ) (P : ℕ)
    (c₀ cPath : ℝ) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid), g.Legal → ∀ [LinearOrder g.TestLabel],
      CutoffGuards (R := g.fine) (n := n) t → CutoffGuards (R := g.coarse) (n := n) t →
    ∀ d : StepData g.X g.Y g.Y g.TestLabel n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (θ : ℝ) (a : Allocation g),
      1 / 2 ≤ θ → θ ≤ 2 → ObservationStep g d φ t U S θ a →
    ∀ j : ℕ, g.LocalCentres t.τ j S →
    ∀ E : Finset g.Y,
      omittedLaw t (d.b * θ) (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅)) E Set.univ ≤ 1 := by
  obtain ⟨c, b₀, hc, hb₀, hom⟩ := historyObservationOmissionAssembly HistoryObservationKernel.proof
    HistorySiteOmission.proof CompactReservedBonds.proof n hn φ hφ t ht hres C P c₀ cPath hC hc₀
    hcPath
  refine ⟨b₀, hb₀, ?_⟩
  intro g hgl _ hg hg' d hb hd hs U S θ a hθ hθ' hstep j hS E
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  have hsmooth := GapChainReverse.centres_smooth hτ hS
  obtain ⟨-, -, hfib, -, hmeas, -⟩ := HistoryObservationKernel.proof n hn φ hφ t C P
    c₀ cPath hC hc₀ hcPath g hgl hg hg' d hd hs U S θ a hθ hθ' hstep hsmooth
  set μ := omittedLaw t (d.b * θ) (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅)) E with hμ
  have hchart : ∀ᵐ V ∂μ, V ∈ chart t.τ := ae_chart _ _ _ _
  have hrev : AEMeasurable (g.reverseJoint φ t d.b U S (d.weights ∅)) μ := by
    have hm : MeasurableSet (chart t.τ : Set (Config g.Y n)) :=
      (CompactLaws.isOpen_chart _).measurableSet
    rw [← Measure.restrict_eq_self_of_ae_mem hchart,
      aemeasurable_restrict_iff_comap_subtype hm]
    exact (Measure.measurable_of_measurable_coe
      (fun V : (chart t.τ : Set (Config g.Y n)) =>
        g.reverseJoint φ t d.b U S (d.weights ∅) V) hmeas).aemeasurable
  rw [← bind_mass hrev (hchart.mono fun V hV => (hfib V hV).2.2.1)]
  exact joint_mass_le_one hc.le (zero_le_one.trans (hb₀.trans hb))
    (hom g hgl hg hg' d hb hd hs U S θ a hθ hθ' hstep hsmooth E)
    fun F => (HistoryRunLaw.proof n hn C P c₀ cPath hC hc₀ hcPath g.coarse hgl.1 _ _ _
      d hd hs F).1

/-- At every level of both chains the level law with omitted cutoffs has mass at most one, once
the strength is large. P2:L1893–1914, L4628–4630. -/
theorem levelLaw_mass_le_one (r : Cal.Rules) (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (s : Compact.Schedule) (hs : s.Valid) (D : Stiff.Chain s hs), H₀ ≤ s.H →
      r.ChainInput D →
    ∀ (ref : Bool) (i : Fin (s.J+1)),
      letI := s.levelNeZero hs ref i
      ∀ E : Finset (s.LevelSite ref i),
        omittedLaw r.t (D.b i.val) ((D.laws ref).U i) E Set.univ ≤ 1 := by
  obtain ⟨hn, -, -, hφ, ht, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hCm, hcD, hcP, -, -, -, hres⟩ := hr
  obtain ⟨b₁, hb₁, hinit⟩ := initial_mass hn r.t ht hres r.Cmove r.Pmove r.cDrop r.cPath
    hCm hcD hcP
  obtain ⟨b₂, -, hobs⟩ := observation_mass hn r.t ht hres hφ r.Cmove r.Pmove r.cDrop r.cPath
    hCm hcD hcP
  refine ⟨max b₁ b₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro s hs D hH hD ref i
  obtain ⟨hsn, -, -, -, -, -, hhist, -, hobsB, hclock, -, hlevel, -⟩ := hD
  rw [← hsn] at hinit hobs
  obtain ⟨hlaw, h0, h1, -⟩ := hhist ref
  obtain ⟨⟨-, hb0, hbpos, hbratio⟩, -, hbH, -⟩ := hclock
  have hbig (k : ℕ) (hk : k ≤ s.J) : max b₁ b₂ ≤ D.b k := hH.trans (hbH k hk)
  have hside := hs.2.2.2.2.2.2.2.2.1 ref
  induction i using Fin.cases with
  | zero =>
    let := s.levelNeZero hs ref 0
    let : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
    let : LinearOrder (InitialLabel (s.sideAt ref 0)) := (D.initial ref).order
    intro E
    obtain ⟨rp, rs, hstep, hpb, hZi⟩ := h0
    have hpb' : (D.initial ref).data.b = s.β := hpb
    have hbb : D.b ((0 : Fin (s.J+1)).val : ℤ) = (D.initial ref).data.b := by
      rw [hpb']
      exact hb0
    have hb : b₁ ≤ (D.initial ref).data.b := by
      rw [← hbb]
      exact (le_max_left _ _).trans (hbig 0 (Nat.zero_le _))
    have h := hinit (s.sideAt ref 0) (hside 0 (Nat.zero_le _)) (hlevel ref 0).1
      (D.initial ref).data hb rp rs hstep E
    have he : omittedLaw r.t (D.b ((0 : Fin (s.J+1)).val : ℤ)) ((D.laws ref).U 0) E =
        omittedLaw r.t (D.initial ref).data.b
          (initialEnergy (D.initial ref).data.b
            fun q => (D.initial ref).data.Z ∅ (spinState q)) E := by
      rw [hbb]
      refine Gap.omittedLaw_congr (fun q hq => ?_) E
      rw [(hlaw.2.1 q hq).2, hZi, hpb']
    exact (congrArg (fun μ : Measure _ => μ Set.univ) he).trans_le h
  | succ i =>
    let := s.levelNeZero hs ref i.castSucc
    let := s.levelNeZero hs ref i.succ
    let := (D.steps ref i).order
    intro E
    obtain ⟨rp, rs, hstep, -, hpb, hZ⟩ := h1 i
    obtain ⟨hleg, -, -, -, -, -, -, -, ⟨Sstar, hcen⟩, -⟩ := hobsB ref i
    have hθ := hbratio i.val i.isLt
    have hbi : 0 < D.b i.val := hbpos i.val i.isLt.le
    have hmul : (D.steps ref i).data.b * s.trialRatio D.b i = D.b (i.succ.val : ℤ) := by
      rw [hpb]
      change D.b i.val * (D.b (i.val + 1) / D.b i.val) = D.b (i.val + 1 : ℕ)
      rw [mul_div_cancel₀ _ hbi.ne']
      push_cast
      rfl
    have hb : b₂ ≤ (D.steps ref i).data.b := by
      rw [hpb]
      exact (le_max_right _ _).trans (hbig i.val i.isLt.le)
    have h := hobs (s.grid hs ref i) hleg (hlevel ref i.castSucc).1 (hlevel ref i.succ).1
      (D.steps ref i).data hb rp rs _ _ _ _ hθ.1 hθ.2 hstep _ hcen.2.1 E
    have he : omittedLaw r.t (D.b (i.succ.val : ℤ)) ((D.laws ref).U i.succ) E =
        omittedLaw r.t ((D.steps ref i).data.b * s.trialRatio D.b i)
          ((s.grid hs ref i).nextEnergy r.φ r.t (D.steps ref i).data.b
            ((D.steps ref i).data.b * s.trialRatio D.b i) ((D.laws ref).U i.castSucc)
            ((D.laws ref).centres i) ((D.steps ref i).data.Z ∅)) E := by
      rw [hmul]
      refine Gap.omittedLaw_congr (fun V hV => ?_) E
      rw [(hlaw.2.2 i V hV).2, hZ, hpb]
      rfl
    exact (congrArg (fun μ : Measure _ => μ Set.univ) he).trans_le h

end CalOmissionMass

end SigmaModel
