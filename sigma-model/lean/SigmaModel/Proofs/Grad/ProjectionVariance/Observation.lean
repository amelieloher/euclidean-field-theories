module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ProjectionVariance.Basic
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The disintegration of one observation step (t.grad.project, P2:L3505 and L3592–3596)

The input field has the compact law of the fine grid. It is obtained by drawing the output
field, then the residual spins, then the history, and undoing the failures.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.GradProjectionVariance

/-- The normalized weight of a measure of finite nonzero mass is a probability. -/
private theorem isProbabilityMeasure_input {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {w : α → ℝ} (hw : Integrable w μ) (hpos : 0 < ∫ x, w x ∂μ) :
    IsProbabilityMeasure (normalize (μ.withDensity fun x => ENNReal.ofReal (w x))) := by
  have hmass : (μ.withDensity fun x => ENNReal.ofReal (w x)) Set.univ =
      ∫⁻ x, ENNReal.ofReal (w x) ∂μ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h0 : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≠ 0 := by
    intro h
    have h1 := (lintegral_eq_zero_iff' hw.aemeasurable.ennreal_ofReal).mp h
    have h2 : ∫ x, w x ∂μ ≤ 0 := integral_nonpos_of_ae <| h1.mono fun x hx =>
      ENNReal.ofReal_eq_zero.mp hx
    exact absurd hpos (not_lt.mpr h2)
  have htop : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≠ ∞ := hw.lintegral_lt_top.ne
  refine ⟨?_⟩
  unfold normalize
  rw [Measure.smul_apply, hmass, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]

variable {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
  {D : ConditionalData g d} {h : StepData g.X g.Y g.Y g.TestLabel (d+1)}
  {θ : ℝ} {alloc : Allocation g} {C α c₀ cPath : ℝ} {P sStar : ℕ}

theorem output_chart (obs : GradObservationInput D h θ alloc C α c₀ cPath P sStar) :
    h.chart = {r | r.1 ∈ chart D.tests.τ} :=
  obs.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1

/-- A field within `2σ` of the centres of a chart output lies in the chart. -/
theorem mem_chart_of_residual (obs : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ) {q : Config g.X (d+1)}
    (hq : ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ) :
    q ∈ chart D.tests.τ := by
  have hτ : 0 < D.tests.τ := obs.2.2.2.2.2.2.1.1.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hguard, -⟩ := obs.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact fun e => ((hguard V hV q hq).1 e).trans (by linarith)

theorem continuousOn_centres (obs : GradObservationInput D h θ alloc C α c₀ cPath P sStar) :
    ContinuousOn (fun V x => (D.centres V x : Amb (d+1))) (chart D.tests.τ) := by
  have hτ : 0 < D.tests.τ := obs.2.2.2.2.2.2.1.1.2.2.2.2.1
  have hsm := obs.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hamb : Continuous (Bg.ambientConfig : Config g.Y (d+1) → g.Y → Amb (d+1)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  refine (hsm.continuousOn.comp hamb.continuousOn fun V hV => ?_).congr fun V _ =>
    (CompactLocalCentres.normalizedExtension_coe
      (fun V x => (D.centres V x : Amb (d+1))) V).symm
  exact CompactLocalCentres.ambientChart_coe _ V fun e => (hV e).trans (by linarith)

/-- The endpoints met by the reverse law: outputs with `Ecut ≤ 3 T`, fields near centres. -/
theorem isCompact_endpoints (obs : GradObservationInput D h θ alloc C α c₀ cPath P sStar) :
    IsCompact {r : State g.X g.Y (d+1) | Ecut D.tests.rate r.2 ≤ 3 * D.tests.T ∧
      ∀ x, residualChord r.1 (D.centres r.2) x ≤ 2 * D.tests.σ} := by
  have hg : CutoffGuards (R := g.coarse) (n := d+1) D.tests := obs.2.2.2.2.2.2.2.1
  have hT : 0 < D.tests.T := hg.1.2.2.2.2.2.2.2.1
  set S : Set (State g.X g.Y (d+1)) := {r | Ecut D.tests.rate r.2 ≤ 3 * D.tests.T} with hS
  have hSc : IsClosed S :=
    (HistoryTerminalData.isClosed_Ecut_le _ _).preimage continuous_snd
  have hmem : ∀ r ∈ S, r.2 ∈ chart D.tests.τ := fun r (hr : Ecut D.tests.rate r.2 ≤ _) =>
    HistoryTerminalData.mem_chart_of_Ecut_le hg (by linarith)
  have hq : Continuous fun r : State g.X g.Y (d+1) => fun x => (r.1 x : Amb (d+1)) :=
    continuous_pi fun x => continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
  have hF : ContinuousOn (fun r : State g.X g.Y (d+1) => fun x =>
      residualChord r.1 (D.centres r.2) x) S := by
    have hc := (continuousOn_centres obs).comp continuous_snd.continuousOn hmem
    refine continuousOn_pi.mpr fun x => ?_
    exact (((continuous_apply x).comp hq).continuousOn.sub
      ((continuous_apply x).comp_continuousOn hc)).norm
  have hclosed := hF.preimage_isClosed_of_isClosed hSc
    (t := {v | ∀ x, v x ≤ 2 * D.tests.σ}) (by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (continuous_apply x) continuous_const)
  exact hclosed.isCompact

/-- The residual law is concentrated on the fields within `2σ` of the centres. -/
theorem ae_compactResidual (obs : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ) :
    ∀ᵐ q ∂compactResidual D V,
      q ∈ chart D.tests.τ ∧ ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ := by
  have hσ : 0 < D.tests.σ := obs.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.1
  set T : Set (Config g.X (d+1)) :=
    {q | ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ} with hT
  have hTm : MeasurableSet T := by
    have hc : IsClosed T := by
      simp only [hT, Set.ofPred_forall]
      refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
      exact ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm
    exact hc.measurableSet
  suffices hs : ∀ᵐ q ∂compactResidual D V, q ∈ T from
    hs.mono fun q hq => ⟨mem_chart_of_residual obs hV hq, hq⟩
  rw [ae_iff]
  change compactResidual D V Tᶜ = 0
  unfold compactResidual Grid.conditionalFine
  rw [withDensity_apply _ hTm.compl, Measure.restrict_restrict hTm.compl]
  refine setLIntegral_eq_zero (hTm.compl.inter (CompactLaws.isOpen_chart _).measurableSet)
    fun q hq => ?_
  obtain ⟨x, hx⟩ := not_forall.mp hq.1
  have h0 : D.tests.ξ (residualChord q (D.centres V) x) = 0 := by
    unfold Tests.ξ
    refine ite_eq_right (not_lt.mpr ?_)
    have h1 : 2 * D.tests.σ ≤ residualChord q (D.centres V) x := (not_le.mp hx).le
    nlinarith
  have h2 : g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V = 0 := by
    unfold Grid.regularIntegrand
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) h0)
  rw [h2, zero_div, ENNReal.ofReal_zero, Pi.zero_apply]

/-- The input field reconstructed from an endpoint and its history. -/
@[expose] def inputField (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (z : State g.X g.Y (d+1) × h.Collection) : Config g.X (d+1) :=
  (Collection.undo z.2 z.1).1

/-- The history kernel of the step: the input field has the compact law of the fine grid, the
joint law is a probability, and it is the composition of the reverse law with the output law.
P2:L1811–1815, L1866–1878. -/
theorem observation_law (hd : 2 ≤ d)
    (obs : GradObservationInput D h θ alloc C α c₀ cPath P sStar) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcP : 0 < cPath)
    (J : Kernel (State g.X g.Y (d+1)) (State g.X g.Y (d+1) × h.Collection))
    (hJ : ∀ r, J r = (h.π ∅ r).map (Prod.mk r)) :
    Measurable (inputField h) ∧ IsProbabilityMeasure h.jointLaw ∧
    h.jointLaw.map (inputField h) = compactLaw D.tests D.b D.incoming.U ∧
    IsProbabilityMeasure (compactLaw D.tests (D.b*θ) (D.output θ)) ∧
    (∀ V ∈ chart D.tests.τ, IsProbabilityMeasure (compactResidual D V)) ∧
    ∃ K : Kernel (Config g.Y (d+1)) (State g.X g.Y (d+1) × h.Collection),
      IsFiniteKernel K ∧
      (∀ᵐ V ∂compactLaw D.tests (D.b*θ) (D.output θ), IsProbabilityMeasure (K V)) ∧
      K ∘ₘ compactLaw D.tests (D.b*θ) (D.output θ) = h.jointLaw ∧
      ∀ V ∈ chart D.tests.τ, K V =
        (J.comap (fun q => (q, V)) measurable_prodMk_right) ∘ₘ compactResidual D V := by
  have obs' := obs
  obtain ⟨hlegal, hbump, hθ1, hθ2, hDb, hDZ, hg1, hg2, hrp, hrs, -, -, hstep, hcen⟩ := obs'
  have hn : 3 ≤ d+1 := by omega
  have hR : 3 ≤ g.coarse := hlegal.1
  have hτ : 0 < D.tests.τ := hg1.1.2.2.2.2.1
  have hjoint := HistoryJointLaw.proof (d+1) hn C P c₀ cPath hC hc₀ hcP g.coarse hR g.X g.Y
    g.TestLabel h hrp hrs
  have hker := HistoryObservationKernel.proof (d+1) hn D.φ hbump D.tests C P c₀ cPath hC hc₀ hcP
    g hlegal hg1 hg2 h hrp hrs D.incoming.U D.centres θ alloc hθ1 hθ2 hstep
    (hcen.mono fun v ⟨hv, hm⟩ => ⟨hv, fun e => (hm e).trans (by linarith)⟩)
  dsimp only at hker
  obtain ⟨hin, -, hV, -, hmeas, hmap, hbind, -⟩ := hker
  have hU : g.nextEnergy D.φ D.tests h.b (h.b*θ) D.incoming.U D.centres (h.Z ∅) =
      D.output θ := by
    unfold ConditionalData.output
    rw [hDZ, mul_comm θ, hDb]
  rw [hU, ← hDb] at hV hmap hbind
  rw [← hDb] at hin hmeas
  have hX : Measurable (inputField h) :=
    (HistorySiteOmission.measurable_collection_undo hrp.normalized).fst
  have hinput : IsProbabilityMeasure h.input :=
    isProbabilityMeasure_input _ hrp.normalizer.1 hrp.normalizer.2
  have hprob : IsProbabilityMeasure h.jointLaw := by
    have h1 : IsProbabilityMeasure
        (h.jointLaw.map fun z => Collection.undo z.2 z.1) := by
      rw [hjoint.2.2.1]
      exact hinput
    exact Measure.isProbabilityMeasure_of_map
      (HistorySiteOmission.measurable_collection_undo hrp.normalized).aemeasurable
  have hfine : h.jointLaw.map (inputField h) = compactLaw D.tests D.b D.incoming.U := by
    rw [← hin, ← hjoint.2.2.1, Measure.map_map measurable_fst
      (HistorySiteOmission.measurable_collection_undo hrp.normalized)]
    rfl
  set μ := compactLaw D.tests (D.b*θ) (D.output θ) with hμ
  have hμp : IsProbabilityMeasure μ := by
    rw [← hmap]
    infer_instance
  have hres : ∀ V ∈ chart D.tests.τ, IsProbabilityMeasure (compactResidual D V) := by
    intro V hVc
    unfold compactResidual
    rw [hDb, hDZ]
    rw [hDb] at hV
    exact (hV V hVc).2.1
  refine ⟨hX, hprob, hfine, hμp, hres, ?_⟩
  classical
  set rev := g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) with hrev
  have hopen : MeasurableSet (chart D.tests.τ : Set (Config g.Y (d+1))) :=
    (CompactLaws.isOpen_chart _).measurableSet
  set K0 : Config g.Y (d+1) → Measure (State g.X g.Y (d+1) × h.Collection) :=
    fun V => if V ∈ chart D.tests.τ then rev V else 0 with hK0
  have hK0m : Measurable K0 := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have he : (fun V => K0 V A) = fun V => if hV : V ∈ chart D.tests.τ then
        (fun W : (chart D.tests.τ : Set (Config g.Y (d+1))) => rev W A) ⟨V, hV⟩
        else (fun _ : ((chart D.tests.τ : Set (Config g.Y (d+1)))ᶜ : Set _) => (0 : ℝ≥0∞))
          ⟨V, hV⟩ := by
      funext V
      by_cases hV' : V ∈ chart D.tests.τ <;> simp [hK0, hV']
    rw [he]
    exact Measurable.dite (hmeas A hA) measurable_const hopen
  have hae : ∀ᵐ V ∂μ, V ∈ chart D.tests.τ :=
    (ae_compactLaw hg2 (D.b*θ) (D.output θ)).mono fun V hV => hV.1
  have hK0p : ∀ᵐ V ∂μ, IsProbabilityMeasure (K0 V) := by
    refine hae.mono fun V hVc => ?_
    simp only [hK0, ite_eq_left hVc]
    exact (hV V hVc).2.2.1
  refine ⟨⟨K0, hK0m⟩, ⟨1, ENNReal.one_lt_top, fun V => ?_⟩, hK0p, ?_, fun V hVc => ?_⟩
  · change K0 V Set.univ ≤ 1
    by_cases hVc : V ∈ chart D.tests.τ
    · have : IsProbabilityMeasure (rev V) := (hV V hVc).2.2.1
      simp only [hK0, ite_eq_left hVc, measure_univ, le_refl]
    · simp [hK0, hVc]
  · refine Eq.trans ?_ hbind.symm
    refine Measure.bind_congr_right (hae.mono fun V hVc => ?_)
    change K0 V = rev V
    exact ite_eq_left hVc
  · change K0 V = _
    rw [hK0]
    simp only [ite_eq_left hVc, hrev, Grid.reverseJoint, compactResidual, hDb, hDZ]
    congr 1
    funext q
    change (h.weights ∅).joint (q, V) = J (q, V)
    rw [hJ]
    rfl

end SigmaModel.GradProjectionVariance

end
