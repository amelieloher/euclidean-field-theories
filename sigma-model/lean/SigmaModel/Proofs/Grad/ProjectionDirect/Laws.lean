module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ProjectionDirect.Derivative
public import SigmaModel.Proofs.Grad.ProjectionDirect.Removal
public import SigmaModel.Proofs.Hist.ObservationKernel.Main
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth
public import SigmaModel.Proofs.Hist.RegularFactor.RegularIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.WithDensity

/-!
# GradProjectionDirect: the laws of one observation step
P2:L3505, L3553, L3575. The regular data of the step, the history law at a fixed
endpoint, the exact marginal of the reverse law, its identification with the joint
law of the compact coupling, and integrability of the removal forms on the residual
support.
-/

public section

namespace SigmaModel.GradProjectionDirect

open MeasureTheory ProbabilityTheory Set Compact Stiff Hist Grad
open SigmaModel.HistoryRegularIntegral
open scoped ENNReal

noncomputable section

variable {d : ℕ} {g : Grid} [LinearOrder g.TestLabel] {D : ConditionalData g d}
  {h : StepData g.X g.Y g.Y g.TestLabel (d+1)} {θ : ℝ} {alloc : Allocation g}
  {C α c₀ cPath : ℝ} {P sStar : ℕ}

omit [LinearOrder g.TestLabel] in
theorem three_le_fine (hg : g.Legal) : 3 ≤ g.fine := by
  obtain ⟨h3, hL, hle, -⟩ := hg
  exact h3.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hle)

/-- The data of the regular density of an observation step. -/
@[expose] def regularData (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar) : RegularData g (d+1) where
  φ := D.φ
  t := D.tests
  b := D.b
  U := D.incoming.U
  S := D.centres
  Z := D.Z
  ρ := D.tests.τ
  ρ' := D.tests.τ / 4
  valid := by
    obtain ⟨-, -, -, -, -, -, hgf, -⟩ := hin
    exact hgf.1
  margin := by
    obtain ⟨-, -, -, -, -, -, hgf, -⟩ := hin
    have : 0 < D.tests.τ := hgf.1.2.2.2.2.1
    linarith
  smoothU := by
    obtain ⟨hg, -, -, -, -, -, hgf, -, hprop, -, -, -, hstep, -⟩ := hin
    obtain ⟨-, -, -, hchart, -, -, henergy, hmean, -⟩ := hstep
    exact HistoryObservationKernel.smooth_incoming (by omega) (three_le_fine hg) D.φ D.tests
      hgf.1 h D.incoming.U hchart henergy hprop.energy.2 hmean
  smoothS := by
    obtain ⟨-, -, -, -, -, -, hgf, -, -, -, -, -, -, hS⟩ := hin
    have : 0 < D.tests.τ := hgf.1.2.2.2.2.1
    exact hS.mono fun v hv => ⟨hv.choose, fun e => (hv.choose_spec e).trans_le (by linarith)⟩
  smoothZ := by
    obtain ⟨hg, -, -, -, -, hZ, -, -, hprop, hsm, -, -, hstep, -⟩ := hin
    obtain ⟨-, -, -, hchart, -⟩ := hstep
    obtain ⟨hC, -, hc₀, hcPath⟩ := hprop.positive
    have h1 := ((HistoryPartitionSmooth.proof (d+1) (by omega) C P c₀ cPath hC hc₀ hcPath
      g.coarse hg.1 g.X g.Y g.TestLabel h hprop hsm).1 ∅ MeasurableSet.empty).1
    rw [hchart, ← hZ] at h1
    exact h1
  residual := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hstep, -⟩ := hin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmargin, -⟩ := hstep
    exact hmargin

/-- The history law of an observation step at a fixed endpoint. -/
structure HistoryFacts (h : StepData g.X g.Y g.Y g.TestLabel (d+1)) : Prop where
  weight : Measurable (Function.uncurry (h.weight ∅))
  finite : IsFiniteMeasure (h.weights ∅).reference
  law : ∀ r ∈ h.chart, 1 ≤ h.Z ∅ r ∧ IsProbabilityMeasure (h.π ∅ r) ∧
    ∀ᵐ γ ∂h.π ∅ r, h.active ∅ r γ

theorem historyFacts (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar) : HistoryFacts h := by
  obtain ⟨hg, -, -, -, -, -, -, -, hprop, hsm, -⟩ := hin
  obtain ⟨hC, -, hc₀, hcPath⟩ := hprop.positive
  obtain ⟨hfin, -, hw, -, -, hat⟩ := HistoryNormalisation.proof (d+1) (by omega) C P c₀ cPath
    hC hc₀ hcPath g.coarse hg.1 g.X g.Y g.TestLabel h hprop hsm ∅ MeasurableSet.empty
  exact ⟨hw, hfin, fun r hr => ⟨(hat r hr).2.1, (hat r hr).2.2.1, (hat r hr).2.2.2⟩⟩

/-- The regular factor is positive and the residual law is a probability. -/
theorem residual_facts (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    (V : Config g.Y (d+1)) (hV : V ∈ chart D.tests.τ) :
    IntegrableOn (fun q => g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V)
      (chart D.tests.τ) (productUnif g.X (d+1)) ∧
    0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V ∧
    IsProbabilityMeasure (compactResidual D V) := by
  have F := historyFacts hd hin
  obtain ⟨hg, hφ, -, -, hb, hZ, hgf, -, hprop, -, -, -, hstep, -⟩ := id hin
  obtain ⟨-, -, -, hchart, -⟩ := hstep
  have hτ : 0 < D.tests.τ := hgf.1.2.2.2.2.1
  refine (regularData hd hin).regular_guards (by omega) hg hφ ?_ hτ (fun q hq V' _ => ?_) V hV
  · change 0 < D.b
    rw [hb]
    exact zero_lt_one.trans_le hprop.positive.2.1
  · change 1 ≤ D.Z (q, V')
    rw [hZ]
    exact (F.law _ (hchart.symm ▸ hq)).1

/-- The exact marginals of the reverse law, P2:L3505 and L3575. -/
theorem observation_laws (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar) :
    (∀ᵐ V ∂compactLaw D.tests (D.b*θ) (D.output θ), V ∈ chart D.tests.τ) ∧
    AEMeasurable (g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅))
      (compactLaw D.tests (D.b*θ) (D.output θ)) ∧
    (∀ᵐ q ∂compactLaw D.tests D.b D.incoming.U, q ∈ chart D.tests.τ) ∧
    omittedLaw D.tests (D.b*θ) (D.output θ) ∅ = compactLaw D.tests (D.b*θ) (D.output θ) ∧
    ∀ Φ : Config g.X (d+1) → ℝ≥0∞, Measurable Φ →
      (∫⁻ V, ∫⁻ z, Φ (Collection.undo z.2 z.1).1
        ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V
        ∂compactLaw D.tests (D.b*θ) (D.output θ)) =
      ∫⁻ q, Φ q ∂compactLaw D.tests D.b D.incoming.U := by
  have F := historyFacts hd hin
  have := F.finite
  have hSm := (regularData hd hin).smoothS
  have hUs := (regularData hd hin).smoothU
  obtain ⟨hg, hφ, hθ1, hθ2, hb, hZ, hgf, hgc, hprop, hsm, -, -, hstep, -⟩ := id hin
  obtain ⟨hC, hb1, hc₀, hcPath⟩ := hprop.positive
  have hn : 3 ≤ d+1 := by omega
  have ht : D.tests.Valid := hgf.1
  have hbpos : 0 < h.b := zero_lt_one.trans_le hb1
  have hobs := HistoryObservationKernel.proof_of HistoryNormalisation.proof HistoryJointLaw.proof
    HistoryRegularIntegral.proof (d+1) hn D.φ hφ D.tests C P c₀ cPath hC hc₀ hcPath g hg hgf hgc
    h hprop hsm D.incoming.U D.centres θ alloc hθ1 hθ2 hstep hSm
  obtain ⟨hinput, -, -, hUs', hmeas, hmap, hjoint, -⟩ := hobs
  have hundo := (HistoryJointLaw.proof (d+1) hn C P c₀ cPath hC hc₀ hcPath g.coarse hg.1
    g.X g.Y g.TestLabel h hprop hsm).2.2.1
  have hout : g.nextEnergy D.φ D.tests h.b (h.b*θ) D.incoming.U D.centres (h.Z ∅) =
      D.output θ := by
    unfold ConditionalData.output
    rw [hb, hZ, mul_comm θ h.b]
  rw [hout] at hUs' hmap hjoint
  rw [← hb] at hmeas hmap hjoint hinput
  set U' := D.output θ with hU'
  set μ := compactLaw D.tests (D.b*θ) U' with hμ
  set κ := g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) with hκ
  have hU'c : ContinuousOn U' (chart D.tests.τ) := by
    have h1 : ContinuousOn (fun q : Config g.Y (d+1) => normalizedExtension U'
        (fun x => (q x : Amb (d+1)))) (chart D.tests.τ) :=
      hUs'.continuousOn.comp (continuous_pi fun x =>
        continuous_subtype_val.comp (continuous_apply x)).continuousOn
        (fun q hq => CompactMinimumTools.chart_ambient_coe _ hq)
    exact h1.congr fun q _ => (CompactMinimumTools.normalizedExtension_coe _ q).symm
  have hUc : ContinuousOn D.incoming.U (chart D.tests.τ) := by
    have h1 : ContinuousOn (fun q : Config g.X (d+1) => normalizedExtension D.incoming.U
        (fun x => (q x : Amb (d+1)))) (chart D.tests.τ) :=
      hUs.continuousOn.comp (continuous_pi fun x =>
        continuous_subtype_val.comp (continuous_apply x)).continuousOn
        (fun q hq => CompactMinimumTools.chart_ambient_coe _ hq)
    exact h1.congr fun q _ => (CompactMinimumTools.normalizedExtension_coe _ q).symm
  have hbθ : 0 < D.b*θ := mul_pos (hb ▸ hbpos) (by linarith)
  obtain ⟨-, -, -, -, hμae, hom0, -⟩ := CompactLawGuards.proof (d+1) g.coarse hn hg.1 D.tests
    ht hgc.2.1 hgc.2.2 (D.b*θ) U' hbθ hU'c
  obtain ⟨-, -, -, -, hine, -⟩ := CompactLawGuards.proof (d+1) g.fine hn (three_le_fine hg)
    D.tests ht hgf.2.1 hgf.2.2 D.b D.incoming.U (hb ▸ hbpos) hUc
  have hae : ∀ᵐ V ∂μ, V ∈ chart D.tests.τ := hμae.mono fun V hV => hV.1
  have hcm : MeasurableSet (chart D.tests.τ : Set (Config g.Y (d+1))) :=
    (CompactLaws.isOpen_chart D.tests.τ).measurableSet
  have hκm : AEMeasurable κ μ := by
    have h1 : AEMeasurable κ (μ.restrict (chart D.tests.τ)) :=
      aemeasurable_restrict_of_measurable_subtype hcm
        (Measure.measurable_of_measurable_coe _ hmeas)
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at h1
  refine ⟨hae, hκm, hine.mono fun q hq => hq.1, hom0, fun Φ hΦ => ?_⟩
  have hu : Measurable (fun z : State g.X g.Y (d+1) × h.Collection =>
      Collection.undo z.2 z.1) :=
    HistorySiteOmission.measurable_collection_undo hprop.normalized
  have hX : Measurable (fun z : State g.X g.Y (d+1) × h.Collection =>
      (Collection.undo z.2 z.1).1) := hu.fst
  have hΦX : Measurable (fun z : State g.X g.Y (d+1) × h.Collection =>
      Φ (Collection.undo z.2 z.1).1) := hΦ.comp hX
  rw [← Measure.lintegral_bind hκm hΦX.aemeasurable, ← hjoint,
    ← lintegral_map hΦ hX, ← hinput, ← hundo, Measure.map_map measurable_fst hu]
  rfl

/-- The joint law of the coupling is the retained reverse law, P2:L3553. -/
theorem transport (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    (V : Config g.Y (d+1)) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure (Ω × Grad.SpinVelocity g d)) [IsFiniteMeasure ν]
    (hmarg : ν.map (fun z => z.2.1) = compactResidual D V) :
    ∃ κr : Kernel (Ω × Grad.SpinVelocity g d) h.Collection, IsSFiniteKernel κr ∧
      (∀ z, κr z = h.π ∅ (z.2.1, V)) ∧
      ν.bind (fun z => (h.π ∅ (z.2.1, V)).map (fun γ => (z, γ))) = ν ⊗ₘ κr ∧
      ∀ Φ : State g.X g.Y (d+1) × h.Collection → ℝ≥0∞, Measurable Φ →
        (∫⁻ y, Φ y ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V) =
          ∫⁻ p, Φ ((p.1.2.1, V), p.2) ∂(ν ⊗ₘ κr) := by
  have F := historyFacts hd hin
  have := F.finite
  have hZm : Measurable (fun r => (h.weights ∅).Z r) :=
    F.weight.stronglyMeasurable.integral_prod_right'.measurable
  have hden : Measurable (fun p : State g.X g.Y (d+1) × h.Collection =>
      ENNReal.ofReal (h.weight ∅ p.1 p.2 / (h.weights ∅).Z p.1)) :=
    (F.weight.div (hZm.comp measurable_fst)).ennreal_ofReal
  have hmv : Measurable (fun z : Ω × Grad.SpinVelocity g d =>
      ((z.2.1, V) : State g.X g.Y (d+1))) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_const
  let f : Ω × Grad.SpinVelocity g d → h.Collection → ℝ≥0∞ := fun z γ =>
    ENNReal.ofReal (h.weight ∅ (z.2.1, V) γ / (h.weights ∅).Z (z.2.1, V))
  have hf : Measurable (Function.uncurry f) :=
    hden.comp ((hmv.comp measurable_fst).prodMk measurable_snd)
  let κ₀ : Kernel (Ω × Grad.SpinVelocity g d) h.Collection :=
    Kernel.const _ (h.weights ∅).reference
  have hs : IsSFiniteKernel (κ₀.withDensity f) :=
    Kernel.IsSFiniteKernel.withDensity κ₀ fun _ _ => ENNReal.ofReal_ne_top
  have hkr (z : Ω × Grad.SpinVelocity g d) : κ₀.withDensity f z = h.π ∅ (z.2.1, V) := by
    rw [Kernel.withDensity_apply _ hf]
    rfl
  refine ⟨κ₀.withDensity f, hs, hkr, ?_, fun Φ hΦ => ?_⟩
  · have hm : Measurable (fun z : Ω × Grad.SpinVelocity g d =>
        (h.π ∅ (z.2.1, V)).map (fun γ => (z, γ))) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs' => ?_
      simp_rw [Measure.map_apply measurable_prodMk_left hs', ← hkr]
      exact Kernel.measurable_kernel_prodMk_left hs'
    ext s hs'
    rw [Measure.compProd_apply hs', Measure.bind_apply hs' hm.aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [Measure.map_apply measurable_prodMk_left hs', hkr]
  · have hj : Measurable (fun q => (h.weights ∅).joint (q, V)) :=
      (HistoryObservationKernel.measurable_joint (h.weights ∅) F.weight).comp
        measurable_prodMk_right
    have hI : Measurable (fun q => ∫⁻ y, Φ y ∂(h.weights ∅).joint (q, V)) :=
      (Measure.measurable_lintegral hΦ).comp hj
    have hΦ' : Measurable (fun p : (Ω × Grad.SpinVelocity g d) × h.Collection =>
        Φ ((p.1.2.1, V), p.2)) :=
      hΦ.comp ((hmv.comp measurable_fst).prodMk measurable_snd)
    unfold Grid.reverseJoint
    rw [Measure.lintegral_bind hj.aemeasurable hΦ.aemeasurable]
    have hc : g.conditionalFine D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅).Z V =
        ν.map (fun z => z.2.1) := by
      obtain ⟨-, -, -, -, -, hZ, -⟩ := hin
      rw [hmarg]
      unfold compactResidual
      rw [hZ]
      rfl
    have hm2 : Measurable (fun z : Ω × Grad.SpinVelocity g d => z.2.1) :=
      measurable_fst.comp measurable_snd
    rw [hc, lintegral_map hI hm2, Measure.lintegral_compProd hΦ']
    refine lintegral_congr fun z => ?_
    rw [hkr]
    exact lintegral_map hΦ measurable_prodMk_left

omit [LinearOrder g.TestLabel] in
/-- The residual law is carried by the compact chart. -/
theorem ae_chart_residual (V : Config g.Y (d+1)) :
    ∀ᵐ q ∂compactResidual D V, q ∈ chart D.tests.τ := by
  unfold compactResidual Grid.conditionalFine
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (CompactLaws.isOpen_chart _).measurableSet)

/-- The residual law sits where every residual chord is at most `2σ`. -/
theorem ae_residual_chord (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    (V : Config g.Y (d+1)) (hV : V ∈ chart D.tests.τ) :
    ∀ᵐ q ∂compactResidual D V, ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ := by
  obtain ⟨hI, -, -⟩ := residual_facts hd hin V hV
  obtain ⟨-, -, -, -, -, -, hgf, -⟩ := hin
  have hσ : 0 < D.tests.σ := hgf.1.2.2.2.2.2.2.2.2.2.2.1
  have hden : AEMeasurable (fun q => ENNReal.ofReal
      (g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V /
        g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V))
      ((productUnif g.X (d+1)).restrict (chart D.tests.τ)) :=
    (hI.aemeasurable.div_const _).ennreal_ofReal
  unfold compactResidual Grid.conditionalFine
  rw [ae_withDensity_iff' hden]
  refine .of_forall fun q hq x => ?_
  refine HistoryObservationKernel.residual_le_of_xi_ne_zero D.tests hσ fun h0 => hq ?_
  have hp : ∏ y, D.tests.ξ (residualChord q (D.centres V) y) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ x) h0
  simp [Grid.regularIntegrand, hp]

/-- The removal form of the average is integrable against the residual law. -/
theorem removal_integrable (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    (u₀ : ℝ) (hu₀ : 0 ≤ u₀) (f : Config g.X (d+1) → ℂ) (hf : Measurable f)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)))
    (V : Config g.Y (d+1)) (hV : V ∈ chart D.tests.τ) (o : g.Y) :
    Integrable (fun q => historyRemoval h u₀ (some o) f (q, V)) (compactResidual D V) := by
  have F := historyFacts hd hin
  have := F.finite
  obtain ⟨-, -, hprob⟩ := residual_facts hd hin V hV
  obtain ⟨hg, -, -, -, -, -, hgf, -, hprop, hsm, -, -, hstep, -⟩ := id hin
  obtain ⟨-, -, -, hchart, -, -, -, -, -, -, -, hmargin, -⟩ := hstep
  have hτ : 0 < D.tests.τ := hgf.1.2.2.2.2.1
  have : NeZero g.coarse := g.coarse_pos
  set S := {q : Config g.X (d+1) | ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ}
    with hS
  have hSc : IsClosed S := by
    have he : S = ⋂ x, {q | residualChord q (D.centres V) x ≤ 2 * D.tests.σ} := by
      ext q
      simp [hS]
    rw [he]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    unfold residualChord
    exact ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm
  set K : Set (State g.X g.Y (d+1)) := (fun q => (q, V)) '' S with hK
  have hKc : IsCompact K := (hSc.isCompact).image (continuous_id.prodMk continuous_const)
  have hKs : K ⊆ h.chart := by
    rintro r ⟨q, hq, rfl⟩
    rw [hchart]
    have h1 := (hmargin V hV q hq).1
    exact fun e => (h1 e).trans (by linarith)
  have hfc : ContinuousOn f (Prod.fst '' h.chart) := by
    have h1 : ContinuousOn (fun q : Config g.X (d+1) => normalizedExtension f
        (fun x => (q x : Amb (d+1)))) (chart D.tests.τ) :=
      hfs.continuousOn.comp (continuous_pi fun x =>
        continuous_subtype_val.comp (continuous_apply x)).continuousOn
        (fun q hq => CompactMinimumTools.chart_ambient_coe _ hq)
    refine (h1.congr fun q _ => (CompactMinimumTools.normalizedExtension_coe _ q).symm).mono ?_
    rintro q ⟨r, hr, rfl⟩
    rw [hchart] at hr
    exact hr
  obtain ⟨M, hM⟩ := removal_bounded h hprop hsm (fun r hr => (F.law r hr).2) u₀ hu₀ o f hfc
    K hKc hKs
  have hm : Measurable (fun q => historyRemoval h u₀ (some o) f (q, V)) :=
    (measurable_removal h hprop.normalized F.weight u₀ o f hf).comp measurable_prodMk_right
  have hae : ∀ᵐ q ∂compactResidual D V, q ∈ S := ae_residual_chord hd hin V hV
  refine Integrable.of_bound hm.aestronglyMeasurable M (hae.mono fun q hq => ?_)
  rw [Real.norm_of_nonneg]
  · exact hM _ ⟨q, hq, rfl⟩
  · unfold historyRemoval StepData.form
    refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

end

end SigmaModel.GradProjectionDirect
