module

public import SigmaModel.Proofs.Grad.ProjectionOmissions.Removal
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Velocity
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Omitted
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Cost
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Gain
public import SigmaModel.Proofs.Hist.ObservationKernel.Main
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# `GradProjectionOmissions` (u.grad.omissions, P2:L3581–3589)

A unit coarse velocity at one site has a lifted velocity which decays exponentially from that
site. So the derivative of the projected test is controlled by the history block gradients with
exponential weights (`GradHistoryBlock`). Under an omitted coarse law the history draw is the
omitted joint law (`HistoryObservationKernel`), whose restored fine spins gain `exp (-c b |D|)`
(`exists_restored_gain`). Bounded column sums and the metric equivalence conclude.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad SigmaModel.Stiff
open SigmaModel.HistoryRegularIntegral
open scoped ENNReal

namespace SigmaModel.GradProjectionOmissions

/-- **One omitted law** (P2:L3583–3589). `ν` is the omitted coarse law and `ω` the omitted joint
law, whose restored fine spins have gain `e`. The site gradient of `F`, bounded by weighted block
gradients, integrates to the weighted incoming and removal costs of the blocks. -/
private theorem omitted_site_le {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    (h : StepData g.X g.Y g.Y g.TestLabel n) {φ : ℝ → ℝ} {t : Tests}
    {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n}
    (hw : Measurable (Function.uncurry (h.weights ∅).weight))
    [SFinite (h.weights ∅).reference]
    (hinput : h.input.map Prod.fst = compactLaw t h.b U)
    (hprob : ∀ V ∈ chart t.τ,
      IsProbabilityMeasure (g.conditionalFine φ t h.b U S (h.Z ∅) V) ∧
        IsProbabilityMeasure (g.reverseJoint φ t h.b U S (h.weights ∅) V))
    (hmeas : ∀ A, MeasurableSet A → Measurable fun V : (chart t.τ : Set (Config g.Y n)) =>
      g.reverseJoint φ t h.b U S (h.weights ∅) V A)
    (hsupp : ∀ V, ∀ᵐ q ∂g.conditionalFine φ t h.b U S (h.Z ∅) V,
      q ∈ chart t.τ ∧ ∀ x, residualChord q (S V) x ≤ 2 * t.σ)
    (hlaw : ∀ q ∈ chart t.τ, ∀ V : Config g.Y n, IsProbabilityMeasure (h.π ∅ (q, V)))
    (hout : h.output =
      {r | Ecut t.rate r.2 < 8 * t.T ∧ ∀ x, residualChord r.1 (S r.2) x ≤ 2 * t.σ})
    (hmap : Measurable fun z : State g.X g.Y n × h.Collection =>
      (Collection.undo z.2 z.1).1)
    (ν : Measure (Config g.Y n))
    (hν : ∀ᵐ V ∂ν, V ∈ chart t.τ ∧ Ecut t.rate V < 8 * t.T)
    (ω : Measure (State g.X g.Y n × h.Collection))
    (hbind : ν.bind (g.reverseJoint φ t h.b U S (h.weights ∅)) = ω)
    {e : ℝ} (he : 0 ≤ e)
    (hgain : h.restoredFine ω ≤ ENNReal.ofReal e • compactLaw t h.b U)
    (F : Config g.Y n → ℂ) (o : g.Y) (G : State g.X g.Y n → ℂ)
    (κ T Sr : g.Y → ℝ) (hκ : ∀ y, 0 ≤ κ y) {K : ℝ} (hK : 0 ≤ K)
    (hsite : ∀ V ∈ chart t.τ, complexSiteSq F V o ≤ K * ∑ y, κ y *
      ∫ q, gradBlockSq h G (q, V) y ∂g.conditionalFine φ t h.b U S (h.Z ∅) V)
    (Fb : g.Y → Config g.X n → ℝ) (Rb : g.Y → State g.X g.Y n → ℝ)
    (hFb : ∀ y, Measurable (Fb y)) (hFb0 : ∀ y X, 0 ≤ Fb y X)
    (hFbi : ∀ y, Integrable (Fb y) (compactLaw t h.b U))
    (hT : ∀ y, T y = ∫ X, Fb y X ∂compactLaw t h.b U)
    (hRb : ∀ y, Measurable (Rb y)) (hRb0 : ∀ y r, 0 ≤ Rb y r)
    (hRbK : ∀ y, ∃ M, ∀ r ∈ h.output, Rb y r ≤ M) (hSr0 : ∀ y, 0 ≤ Sr y)
    (hSr : ∀ y, ∫ V, ∫ q, Rb y (q, V) ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν ≤ Sr y)
    {B₁ e₁ E : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (heE : e ≤ E) (he₁E : e₁ ≤ E)
    (hblock : ∀ y, ∀ q ∈ chart t.τ, ∀ V : Config g.Y n, gradBlockSq h G (q, V) y ≤
      B₁ * ∫ γ, Fb y (Collection.undo γ (q, V)).1 ∂h.π ∅ (q, V) + B₁ * e₁ * Rb y (q, V)) :
    ∫ V, complexSiteSq F V o ∂ν ≤ K * ∑ y, κ y * (B₁ * E * (T y + Sr y)) := by
  set rev := g.reverseJoint φ t h.b U S (h.weights ∅) with hrev
  set π := g.conditionalFine φ t h.b U S (h.Z ∅) with hπ
  set good : Config g.Y n → Prop := fun V => V ∈ chart t.τ ∧ Ecut t.rate V < 8 * t.T with hgood
  have hcY : MeasurableSet (chart t.τ : Set (Config g.Y n)) :=
    (CompactLaws.isOpen_chart _).measurableSet
  have hch : ∀ᵐ V ∂ν, V ∈ chart t.τ := hν.mono fun V hV => hV.1
  have haem : AEMeasurable rev ν := by
    have h1 : AEMeasurable rev (ν.restrict (chart t.τ)) :=
      aemeasurable_restrict_of_measurable_subtype hcY
        (Measure.measurable_of_measurable_coe _ fun A hA => hmeas A hA)
    rwa [Measure.restrict_eq_self_of_ae_mem hch] at h1
  have hfin : IsFiniteMeasure ν := by
    have h1 : ω univ = ν univ := by
      rw [← hbind, Measure.bind_apply MeasurableSet.univ haem, ← lintegral_one]
      refine lintegral_congr_ae (hch.mono fun V hV => ?_)
      exact (hprob V hV).2.measure_univ
    have h2 := hgain univ
    rw [StepData.restoredFine, Measure.map_apply hmap MeasurableSet.univ, preimage_univ,
      Measure.smul_apply, smul_eq_mul, h1] at h2
    have h3 : compactLaw t h.b U univ ≤ 1 := by
      rw [← hinput, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      unfold StepData.input SigmaModel.normalize
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    exact ⟨h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (h3.trans_lt ENNReal.one_lt_top))⟩
  have hsuppg : ∀ V, good V → ∀ᵐ q ∂π V, q ∈ chart t.τ := fun V _ =>
    (hsupp V).mono fun q hq => hq.1
  have hlawg : ∀ V, good V → ∀ q ∈ chart t.τ, IsProbabilityMeasure (h.π ∅ (q, V)) :=
    fun V _ q hq => hlaw q hq V
  have hE : 0 ≤ E := he.trans heE
  have hT0 : ∀ y, 0 ≤ T y := fun y => (hT y).symm ▸ integral_nonneg (hFb0 y)
  -- the block gradient under the omitted law
  have hblocks : ∀ y, ∫⁻ V, ∫⁻ q, ENNReal.ofReal (gradBlockSq h G (q, V) y) ∂π V ∂ν ≤
      ENNReal.ofReal (B₁ * E * (T y + Sr y)) := by
    intro y
    obtain ⟨Kh, hKh⟩ := hRbK y
    have h1 := lintegral_block_le h φ t U S hw (V₀ := good) ν ω (compactLaw t h.b U) hν haem
      hbind hmap (e := e) (c₁ := B₁) (c₂ := B₁ * e₁) he hB₁ (mul_nonneg hB₁ he₁) hgain hlawg
      hsuppg (fun V hV => (hprob V hV.1).1) (fun r => gradBlockSq h G r y) (Rb y) (Fb y)
      (hFb y) (hFb0 y) (hFbi y) (hRb y) (hRb0 y) (fun V _ q hq => hblock y q hq V) Kh
      (fun V hV => (hsupp V).mono fun q hq => hKh _ (by
        rw [hout]
        exact ⟨hV.2, hq.2⟩))
      (hSr0 y) (hSr y)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hT y, mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he₁E hB₁) (hSr0 y))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right heE (hT0 y)) hB₁
  refine integral_le_of_blocks ν π (fun V => complexSiteSq F V o) (measurable_complexSiteSq F o)
    (fun V => gradSiteSq_nonneg F V o) (fun y V q => gradBlockSq h G (q, V) y)
    (fun y V q => gradBlockSq_nonneg' ..) κ (fun y => B₁ * E * (T y + Sr y)) hκ
    (fun y => mul_nonneg (mul_nonneg hB₁ hE) (add_nonneg (hT0 y) (hSr0 y))) hK
    (hch.mono hsite) (fun y => ?_) hblocks
  exact aemeasurable_lintegral_cond h φ t U S hw (V₀ := good) ν hν haem hlawg hsuppg
    (G := fun r => ENNReal.ofReal (gradBlockSq h G r y))
    (measurable_gradBlockSq h G y).ennreal_ofReal

/-- The regular integral of an observation step, on the whole chart. -/
private noncomputable def stepRegular {g : Grid} [LinearOrder g.TestLabel] {d : ℕ}
    {D : ConditionalData g d} {h : StepData g.X g.Y g.Y g.TestLabel (d+1)} {θ : ℝ}
    {alloc : Allocation g} {C α c₀ cPath : ℝ} {P sStar : ℕ} (hn : 3 ≤ d + 1) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcPath : 0 < cPath)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar) :
    RegularData g (d+1) where
  φ := D.φ
  t := D.tests
  b := h.b
  U := D.incoming.U
  S := D.centres
  Z := h.Z ∅
  ρ := D.tests.τ
  ρ' := D.tests.τ / 4
  valid := hin.2.2.2.2.2.2.1.1
  margin := by
    have hτ : 0 < D.tests.τ := hin.2.2.2.2.2.2.1.1.2.2.2.2.1
    linarith
  smoothU := by
    obtain ⟨hleg, -, -, -, -, -, hgf, -, hprop, -, -, -, hobs, -⟩ := hin
    obtain ⟨-, -, -, hchart, -, -, henergy, hmean, -⟩ := hobs
    have hfine : 3 ≤ g.fine := by
      obtain ⟨h3, hL, hle, -⟩ := hleg
      exact h3.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hle)
    exact HistoryObservationKernel.smooth_incoming hn hfine D.φ D.tests hgf.1 h D.incoming.U
      hchart henergy hprop.energy.2 hmean
  smoothS := by
    have hτ : 0 < D.tests.τ := hin.2.2.2.2.2.2.1.1.2.2.2.2.1
    refine hin.2.2.2.2.2.2.2.2.2.2.2.2.2.mono fun v hv => ?_
    obtain ⟨h0, hq⟩ := hv
    exact ⟨h0, fun e => (hq e).trans (by linarith)⟩
  smoothZ := by
    obtain ⟨hleg, -, -, -, -, -, -, -, hprop, hsmooth, -, -, hobs, -⟩ := hin
    obtain ⟨-, -, -, hchart, -⟩ := hobs
    have hpart := ((HistoryPartitionSmooth.proof_of HistoryInverseSupport.proof
      HistoryNormalisation.proof (d+1) hn C P c₀ cPath hC hc₀ hcPath g.coarse hleg.1
      g.X g.Y g.TestLabel h hprop hsmooth).1 ∅ MeasurableSet.empty).1
    rwa [hchart] at hpart
  residual := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hobs, -⟩ := hin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmargin, -⟩ := hobs
    exact hmargin

section Step

variable {g : Grid} [LinearOrder g.TestLabel] {d : ℕ} {D : ConditionalData g d}
  {h : StepData g.X g.Y g.Y g.TestLabel (d+1)} {θ : ℝ} {alloc : Allocation g}
  {C α c₀ cPath : ℝ} {P sStar : ℕ} (hn : 3 ≤ d + 1) (hC : 1 ≤ C) (hc₀ : 0 < c₀)
  (hcPath : 0 < cPath) (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)

include hn hC hc₀ hcPath hin

/-- The history partition function and law on the chart. -/
private theorem step_law (q : Config g.X (d+1)) (hq : q ∈ chart D.tests.τ)
    (V : Config g.Y (d+1)) : 1 ≤ h.Z ∅ (q, V) ∧ IsProbabilityMeasure (h.π ∅ (q, V)) := by
  obtain ⟨hleg, -, -, -, -, -, -, -, hprop, hsmooth, -, -, hobs, -⟩ := hin
  obtain ⟨-, -, -, hchart, -⟩ := hobs
  obtain ⟨-, -, -, -, -, hat⟩ := HistoryNormalisation.proof (d+1) hn C P c₀ cPath hC hc₀
    hcPath g.coarse hleg.1 g.X g.Y g.TestLabel h hprop hsmooth ∅ MeasurableSet.empty
  have hr : (q, V) ∈ h.chart := by
    rw [hchart]
    exact hq
  exact ⟨(hat _ hr).2.1, (hat _ hr).2.2.1⟩

/-- The regular integral is positive and integrable on the chart. -/
private theorem step_guards : Guards (stepRegular hn hC hc₀ hcPath hin) ∧
    ∀ V ∈ chart D.tests.τ, IsProbabilityMeasure
      (g.conditionalFine D.φ D.tests h.b D.incoming.U D.centres (h.Z ∅) V) := by
  have hZ1 := fun q hq V => (step_law hn hC hc₀ hcPath hin q hq V).1
  set R := stepRegular hn hC hc₀ hcPath hin with hRdef
  have hτ : 0 < D.tests.τ := hin.2.2.2.2.2.2.1.1.2.2.2.2.1
  have hg := R.regular_guards hn hin.1 hin.2.1
    (zero_lt_one.trans_le hin.2.2.2.2.2.2.2.2.1.positive.2.1) hτ fun q hq V _ => hZ1 q hq V
  exact ⟨⟨by omega, fun r hr => zero_le_one.trans (hZ1 r.1 hr r.2),
    fun V hV => (hg V hV).1, fun V hV => (hg V hV).2.1⟩, fun V hV => (hg V hV).2.2⟩

/-- **One omitted law of an observation step** (P2:L3583–3589). -/
private theorem step_omitted_le {u₀ : ℝ} (hu : 0 ≤ u₀) {f : Config g.X (d+1) → ℂ}
    (hf : Measurable f) (hfc : ContinuousOn f (Prod.fst '' h.chart)) {e : ℝ} (he : 0 ≤ e)
    (hgain : h.output ⊆ h.running →
      (∀ j : Bond g.coarse, ∀ r ∈ h.running,
        (h.rules (Sum.inr (Sum.inl (Sum.inl j)))).pass r =
          Real.exp (-h.b * D.tests.ζ * D.tests.B D.tests.δ (chord r.2 j) / 4)) →
      ∀ Ds : Finset g.Y, Ds.Nonempty →
        h.restoredFine (h.omittedJoint (observationCutoffLabels g Ds)
          {r | r.2 ∈ badOutput D.tests Ds}) ≤ ENNReal.ofReal e • h.input.map Prod.fst)
    {F : Config g.Y (d+1) → ℂ} {o : g.Y} {G : State g.X g.Y (d+1) → ℂ}
    {κ T Sr : g.Y → ℝ} (hκ : ∀ y, 0 ≤ κ y) {K : ℝ} (hK : 0 ≤ K)
    (hsite : ∀ V ∈ chart D.tests.τ, complexSiteSq F V o ≤ K * ∑ y, κ y *
      ∫ q, gradBlockSq h G (q, V) y
        ∂g.conditionalFine D.φ D.tests h.b D.incoming.U D.centres (h.Z ∅) V)
    (hψi : ∀ y, Integrable (fun X => ∑ x, if h.block x = y then complexSiteSq f X x else 0)
      (compactLaw D.tests h.b D.incoming.U))
    (hT : ∀ y, T y = ∫ X, (∑ x, if h.block x = y then complexSiteSq f X x else 0)
      ∂compactLaw D.tests h.b D.incoming.U)
    (hSr0 : ∀ y, 0 ≤ Sr y)
    (hSr : ∀ y, ∀ Ds : Finset g.Y, ∫ V, residualRemoval D h u₀ (some y) f V
      ∂omittedLaw D.tests (D.b * θ) (D.output θ) Ds ≤ Sr y)
    {B₁ e₁ E : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (heE : e ≤ E) (he₁E : e₁ ≤ E)
    (hblock : ∀ y, ∀ q ∈ chart D.tests.τ, ∀ V : Config g.Y (d+1), gradBlockSq h G (q, V) y ≤
      B₁ * ∫ γ, (∑ x, if h.block x = y then
          complexSiteSq f (Collection.undo γ (q, V)).1 x else 0) ∂h.π ∅ (q, V) +
        B₁ * e₁ * historyRemoval h u₀ (some y) f (q, V))
    {Ds : Finset g.Y} (hDs : Ds.Nonempty) :
    ∫ V, complexSiteSq F V o ∂omittedLaw D.tests (D.b * θ) (D.output θ) Ds ≤
      K * ∑ y, κ y * (B₁ * E * (T y + Sr y)) := by
  have hlaw : ∀ q ∈ chart D.tests.τ, ∀ V : Config g.Y (d+1),
      IsProbabilityMeasure (h.π ∅ (q, V)) := fun q hq V =>
    (step_law hn hC hc₀ hcPath hin q hq V).2
  have hae : ∀ V, ∀ᵐ q ∂g.conditionalFine D.φ D.tests h.b D.incoming.U D.centres (h.Z ∅) V,
      q ∈ chart D.tests.τ ∧ ∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ :=
    fun V => ae_residual (stepRegular hn hC hc₀ hcPath hin) V
  obtain ⟨hleg, hbump, hθ1, hθ2, hDb, hDZ, hgf, hgc, hprop, hsmooth, -, -, hobs,
    hcentres⟩ := hin
  have hτ : 0 < D.tests.τ := hgf.1.2.2.2.2.1
  have hkernel := HistoryObservationKernel.proof_of HistoryNormalisation.proof
    HistoryJointLaw.proof HistoryRegularIntegral.proof (d+1) hn D.φ hbump D.tests C P c₀ cPath
    hC hc₀ hcPath g hleg hgf hgc h hprop hsmooth D.incoming.U D.centres θ alloc hθ1 hθ2 hobs
    (hcentres.mono fun v hv => by
      obtain ⟨h0, hq⟩ := hv
      exact ⟨h0, fun j => (hq j).trans (by linarith)⟩)
  dsimp only at hkernel
  obtain ⟨hinput, -, hfineV, -, hmeas, -, -, hbindD⟩ := hkernel
  obtain ⟨-, -, -, -, -, houtput, -, -, -, -, hrun, -, hpass⟩ := hobs
  obtain ⟨hwfin, -, hw, -, -, -⟩ := HistoryNormalisation.proof (d+1) hn C P c₀ cPath hC hc₀
    hcPath g.coarse hleg.1 g.X g.Y g.TestLabel h hprop hsmooth ∅ MeasurableSet.empty
  have := hwfin
  have hU : D.output θ =
      g.nextEnergy D.φ D.tests h.b (h.b * θ) D.incoming.U D.centres (h.Z ∅) := by
    unfold ConditionalData.output
    rw [hDb, hDZ, mul_comm]
  have hSle : ∀ y, ∫ V, ∫ q, historyRemoval h u₀ (some y) f (q, V)
      ∂g.conditionalFine D.φ D.tests h.b D.incoming.U D.centres (h.Z ∅) V
      ∂omittedLaw D.tests (D.b * θ) (D.output θ) Ds ≤ Sr y := by
    intro y
    refine le_trans (le_of_eq ?_) (hSr y Ds)
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    change _ = ∫ q, historyRemoval h u₀ (some y) f (q, V) ∂compactResidual D V
    unfold compactResidual
    rw [hDb, hDZ]
  rw [hDb] at hSle ⊢
  refine omitted_site_le h hw hinput (fun V hV => (hfineV V hV).2.imp_right And.left) hmeas
    hae hlaw houtput (measurable_fst.comp (HistoryJetInsertion.measurable_collection_undo hprop))
    _ (ae_omittedLaw _ _ _ _) (h.omittedJoint (observationCutoffLabels g Ds)
      {r | r.2 ∈ badOutput D.tests Ds}) (by rw [hU]; exact hbindD Ds) he
    (hinput ▸ hgain hrun (fun j r hr => hpass _ r hr) Ds hDs) F o G κ T Sr hκ hK hsite
    (fun y X => ∑ x, if h.block x = y then complexSiteSq f X x else 0)
    (fun y => historyRemoval h u₀ (some y) f) (fun y => ?_) (fun y X => ?_) hψi hT
    (fun y => measurable_historyRemoval hn hC hc₀ hcPath hleg.1 hprop hsmooth u₀ y hf)
    (fun y r => gradHistoryRemoval_nonneg h u₀ _ f r)
    (fun y => exists_historyRemoval_le hn hC hc₀ hcPath hleg.1 hprop hsmooth hu y hfc)
    hSr0 hSle hB₁ he₁ heE he₁E hblock
  · refine Finset.measurable_sum _ fun x _ => ?_
    split
    · exact measurable_complexSiteSq f x
    · exact measurable_const
  · refine Finset.sum_nonneg fun x _ => ?_
    split
    · exact gradSiteSq_nonneg ..
    · exact le_rfl

end Step

end SigmaModel.GradProjectionOmissions

namespace SigmaModel

open GradProjectionOmissions

/-- u.grad.omissions, P2:L3581–3589, from the history block gradients. -/
theorem GradProjectionOmissions.proof_of (hHist : GradHistoryBlock.Stmt) :
    GradProjectionOmissions.Stmt := by
  intro d L _ _ C α c₀ cPath u₀ a B c Kvel hC hα hc₀ hcPath hu huα ha hB hc _ t hres P sStar
  by_cases ht : t.Valid
  swap
  · refine ⟨1, 1, 1, one_pos, one_pos, le_rfl, ?_⟩
    intro g _ D h θ alloc _ _ htests hin
    obtain ⟨-, -, -, -, -, -, hgf, -⟩ := hin
    exact absurd (htests ▸ hgf.1) ht
  have hn : 3 ≤ d + 1 := by omega
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, hb₁, hblock⟩ :=
    hHist (d+1) hn C α c₀ cPath u₀ hC hα hc₀ hcPath hu huα P sStar
  obtain ⟨Sa, hSa, hsumS⟩ := CompactLocalCentres.exp_siteDist_sum ha
  set K := ((d+1 : ℕ) : ℝ) * ((4 * B ^ 2 + 1) * C * Sa) with hKdef
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hSa0 : 0 < Sa := zero_lt_one.trans_le hSa
  have hK0 : 0 < K := mul_pos (by positivity) (mul_pos (mul_pos (by positivity) hC0) hSa0)
  obtain ⟨co, bo, hco, -, hgainAll⟩ :=
    exists_restored_gain (d+1) hn t ht hres C P c₀ cPath hC hc₀ hcPath
  refine ⟨K * B₁ * Sa * (B+1), min co c₁, max b₁ bo, by positivity, lt_min hco hc₁,
    hb₁.trans (le_max_left _ _), ?_⟩
  intro g _ D h θ alloc _ hb htests hin W W' A hmet hlift f hf hsm hcost
  dsimp only
  have hin' := hin
  obtain ⟨hleg, hbump, hθ1, hθ2, hDb, hDZ, hgf, hgc, hprop, hsmooth, hinc, -, hobs,
    hcentres2⟩ := hin
  subst htests
  have hbh : b₁ ≤ h.b := hDb ▸ (le_max_left _ _).trans hb
  have hbo : bo ≤ h.b := hDb ▸ (le_max_right _ _).trans hb
  have hb0 : 0 < h.b := zero_lt_one.trans_le hprop.positive.2.1
  have hcoarse : 3 ≤ g.coarse := hleg.1
  have hτ : 0 < D.tests.τ := ht.2.2.2.2.1
  obtain ⟨hblk, hobsblk, -, hchart, -⟩ := hobs
  have hblockOf : h.blockOf = blockLabel g := by
    unfold StepData.blockOf blockLabel
    rw [hblk, hobsblk]
  -- the regular integral
  set R := stepRegular hn hC hc₀ hcPath hin' with hRdef
  obtain ⟨hR, hprob⟩ := step_guards hn hC hc₀ hcPath hin'
  have hinch : ∀ q ∈ chart D.tests.τ, ∀ V : Config g.Y (d+1), (q, V) ∈ h.chart := by
    intro q hq V
    rw [hchart]
    exact hq
  have hresid : ∀ V : Config g.Y (d+1),
      compactResidual D V = g.conditionalFine D.φ D.tests h.b D.incoming.U D.centres (h.Z ∅) V := by
    intro V
    unfold compactResidual
    rw [hDb, hDZ]
  -- the history average
  have hfsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f)
      (ambientChart (Prod.fst '' h.chart)) := by
    refine hsm.mono fun v hv => ?_
    obtain ⟨h0, r, hr, hrq⟩ := hv
    rw [hchart] at hr
    exact ⟨h0, hrq ▸ hr⟩
  have hfc : ContinuousOn f (Prod.fst '' h.chart) := by
    refine (HistoryObservationKernel.continuousOn_of_normalizedExtension
      hsm.continuousOn).mono ?_
    rintro q ⟨r, hr, rfl⟩
    rw [hchart] at hr
    exact hr
  have hblockr := fun r hr => hblock g.coarse hcoarse g.X g.Y g.TestLabel h hbh hprop hsmooth
    hinc f hf hfsm r hr
  set G := historyMean h f with hG
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart R) := by
    have h0 : ((fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩,
        fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩) : State g.X g.Y (d+1)) ∈ h.chart := by
      refine hinch _ (fun e => ?_) _
      simpa [chord] using hτ
    have h1 := (hblockr _ h0).2.1
    rw [hchart] at h1
    exact h1
  have hF : projectedTest D h f = average R G := by
    funext V
    unfold projectedTest average
    rw [hresid]
    rfl
  rw [hF]
  -- the incoming and the removal cost of the blocks
  obtain ⟨hψi, hTsum⟩ := sum_blocks_le_gradientCost h.block D.tests h.b Kvel D.incoming.U W f
    hB hmet (hDb ▸ hcost)
  rw [← show gradientCost D.tests D.b Kvel D.incoming.U W f =
    gradientCost D.tests h.b Kvel D.incoming.U W f by rw [hDb]] at hTsum
  set T : g.Y → ℝ := fun y => ∫ X, (∑ x, if h.block x = y then complexSiteSq f X x else 0)
    ∂compactLaw D.tests h.b D.incoming.U with hT
  have hT0 : ∀ y, 0 ≤ T y := fun y => integral_nonneg fun X => Finset.sum_nonneg fun x _ => by
    split
    · exact gradSiteSq_nonneg ..
    · exact le_rfl
  set Rc : Option g.Y → Config g.Y (d+1) → ℝ := fun o => residualRemoval D h u₀ o f with hRc
  set Sr : g.Y → ℝ := fun y => sSup (range fun Ds : Finset g.Y =>
    ∫ V, Rc (some y) V ∂omittedLaw D.tests (D.b * θ) (D.output θ) Ds) with hSr
  have hRc0 : ∀ o V, 0 ≤ Rc o V := fun o V =>
    integral_nonneg fun q => gradHistoryRemoval_nonneg h u₀ o f (q, V)
  have hSr0 : ∀ y, 0 ≤ Sr y := fun y => Real.sSup_nonneg (by
    rintro _ ⟨Ds, rfl⟩
    exact integral_nonneg (hRc0 _))
  have hSsum : ∑ y, Sr y ≤ removalCost D.tests (D.b * θ) (D.output θ) Rc :=
    le_add_of_nonneg_left (integral_nonneg (hRc0 none))
  -- the site bounds
  refine total_le (fun o y => Real.exp (-a * siteDist o y)) T Sr hT0 hSr0 hK0.le hB₁.le
    (Real.exp_pos _).le hSa0.le hB.le (fun y => ?_) hTsum hSsum
    (gradRemovalCost_nonneg _ _ _ _ hRc0) (gradCost_nonneg ..)
    (Finset.sum_le_sum fun o _ => Real.sSup_le ?_ ?_)
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_)) (hsumS g.coarse y)
    rw [Bg.PathGeometry.dist_comm o y]
  · rintro _ ⟨Ds, hDs, rfl⟩
    refine step_omitted_le hn hC hc₀ hcPath hin' hu.le hf hfc (Real.exp_pos (-co * h.b)).le
      (fun hrun hpass => hgainAll g hcoarse h hbo hprop hsmooth hrun hpass)
      (F := average R G) (o := o) (G := G) (κ := fun y => Real.exp (-a * siteDist o y))
      (T := T) (Sr := Sr) (fun y => (Real.exp_pos _).le) hK0.le (fun V hV =>
        complexSiteSq_average_le (D := D) h (R := R) hR rfl rfl hresid hGs hlift hB.le
          (mul_nonneg hc.le (hDb ▸ hb0.le)) hC0.le hprop.blockSize hblockOf (hsumS g.coarse) hV
          (hprob V hV) o) hψi (fun y => rfl) hSr0
      (fun y Ds' => le_csSup (finite_range _).bddAbove ⟨Ds', rfl⟩) hB₁.le
      (Real.exp_pos (-c₁ * h.b)).le ?_ ?_
      (fun y q hq V => (hblockr (q, V) (hinch q hq V)).2.2.2.2 y) hDs
    · rw [hDb]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left _ _)) hb0.le)
    · rw [hDb]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right _ _)) hb0.le)
  · exact mul_nonneg hK0.le (Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hB₁.le (Real.exp_pos _).le) (add_nonneg (hT0 y) (hSr0 y))))

end SigmaModel
