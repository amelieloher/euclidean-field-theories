module

public import SigmaModel.Statements.Grad.Assembly
public import SigmaModel.Proofs.Grad.ProjectionDirect.Laws
public import SigmaModel.Proofs.Grad.ProjectionDirect.Direction

/-!
# GradProjectionDirect: one tangent direction at one endpoint
P2:L3553–3575. The derivative of the projected average along a tangent direction is
paired with the velocity in the joint law of the compact coupling, and the history
score is a remainder.
-/

public section

namespace SigmaModel.GradProjectionDirect

open MeasureTheory ProbabilityTheory Set Compact Stiff Hist Grad
open SigmaModel.HistoryRegularIntegral
open scoped ENNReal

noncomputable section

variable {g : Grid} {d : ℕ} [LinearOrder g.TestLabel] {D : ConditionalData g d}
  {h : StepData g.X g.Y g.Y g.TestLabel (d+1)} {θ : ℝ} {alloc : Allocation g}
  {C α c₀ cPath : ℝ} {P sStar : ℕ}

/-- The part of the history block statement used here, at one test. -/
@[expose] def BlockData (h : StepData g.X g.Y g.Y g.TestLabel (d+1))
    (f : Config g.X (d+1) → ℂ) (u₀ κ : ℝ) : Prop :=
  ∀ r ∈ h.chart, MemLp (historyTest h f r) 2 (h.π ∅ r) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (historyMean h f ∘ splitState))
      (ambientChart (splitState ⁻¹' h.chart)) ∧
    ∀ u : g.X ⊕ g.Y → Amb (d+1), Tangent (joinState r) u →
      fderiv ℝ (normalizedExtension (historyMean h f ∘ splitState))
          (Bg.ambientConfig (joinState r)) u =
        (∫ Γ, fderiv ℝ (normalizedExtension f) (Bg.ambientConfig (Collection.undo Γ r).1)
          (gradUndoVelocity h r Γ u) ∂h.π ∅ r) +
          histCov (h.π ∅ r) (fun Γ => (∑ z, h.score ∅ r z (u z) Γ : ℝ)) (historyTest h f r) ∧
      ∀ o, (∀ z, h.blockOf z ≠ o → u z = 0) →
        ‖histCov (h.π ∅ r) (fun Γ => (∑ z, h.score ∅ r z (u z) Γ : ℝ))
          (historyTest h f r)‖ ^ 2 ≤ κ ^ 2 * countSq u * historyRemoval h u₀ (some o) f r

/-- The estimate of one tangent direction, P2:L3570–3575. -/
theorem direction_at (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    {Kvel : ℝ} {W : Matrix g.X g.X ℝ}
    (hWco : ∀ q : Config g.X (d+1), q ∈ chart D.tests.τ →
      ∀ v, Tangent q v → countSq v/2 ≤ metric Kvel W q v)
    {f : Config g.X (d+1) → ℂ} (hf : Measurable f)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)))
    {u₀ κ : ℝ} (hu₀ : 0 ≤ u₀) (hκ : 0 < κ) (hblock : BlockData h f u₀ κ)
    (hsc : ∀ r ∈ h.chart, ∀ z v, MemLp (h.score ∅ r z v) 2 (h.π ∅ r))
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ) {w : g.Y → Amb (d+1)} (hw : Tangent V w)
    (hXc : ∀ᵐ y ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V,
      (Collection.undo y.2 y.1).1 ∈ chart D.tests.τ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure (Ω × Grad.SpinVelocity g d))
    [IsProbabilityMeasure ν]
    (hmarg : ν.map (fun z => z.2.1) = compactResidual D V)
    (htanν : ∀ᵐ z ∂ν, Tangent z.2.1 z.2.2)
    (hder : ∀ F : Config g.X (d+1) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart D.tests.τ)) →
      Integrable (fun z => derivative F z.2.1 z.2.2) ν ∧
      derivative (fun V' => ∫ q, F q ∂compactResidual D V') V w =
        ∫ z, derivative F z.2.1 z.2.2 ∂ν)
    (hXm : Measurable (fun p : (Ω × Grad.SpinVelocity g d) × h.Collection =>
      (Collection.undo p.2 (p.1.2.1, V)).1))
    (hYm : AEMeasurable (fun p : (Ω × Grad.SpinVelocity g d) × h.Collection =>
        gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w))
      (ν.bind (fun z => (h.π ∅ (z.2.1, V)).map (fun Γ => (z, Γ)))))
    (htan : ∀ᵐ p ∂ν.bind (fun z => (h.π ∅ (z.2.1, V)).map (fun Γ => (z, Γ))),
      Tangent (Collection.undo p.2 (p.1.2.1, V)).1
        (gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w)))
    (hMi : Integrable (fun p : (Ω × Grad.SpinVelocity g d) × h.Collection =>
        metric Kvel W (Collection.undo p.2 (p.1.2.1, V)).1
          (gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w)))
      (ν.bind (fun z => (h.π ∅ (z.2.1, V)).map (fun Γ => (z, Γ)))))
    {m : ℝ} (hMle : (∫ p, metric Kvel W (Collection.undo p.2 (p.1.2.1, V)).1
        (gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w))
      ∂ν.bind (fun z => (h.π ∅ (z.2.1, V)).map (fun Γ => (z, Γ)))) ≤ m)
    (Hr Hi : Config g.X (d+1) → ℝ≥0∞) (hHr : Measurable Hr) (hHi : Measurable Hi)
    (hHrv : ∀ q ∈ chart D.tests.τ, Hr q = ENNReal.ofReal
      (dualSq q (metric Kvel W q) (derivative (fun q => (f q).re) q).toLinearMap))
    (hHiv : ∀ q ∈ chart D.tests.τ, Hi q = ENNReal.ofReal
      (dualSq q (metric Kvel W q) (derivative (fun q => (f q).im) q).toLinearMap))
    (hHrf : (∫⁻ y, Hr (Collection.undo y.2 y.1).1
      ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V) ≠ ∞)
    (hHif : (∫⁻ y, Hi (Collection.undo y.2 y.1).1
      ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V) ≠ ∞)
    {ε cu : ℝ} (hε : 0 < ε) (hcui : Integrable (fun z => countSq (Sum.elim z.2.2 w)) ν)
    (hcu : ∫ z, countSq (Sum.elim z.2.2 w) ∂ν ≤ cu) :
    (derivative (fun q => (projectedTest D h f q).re) V w) ^ 2 ≤
        (1 + ε) * (m * (∫⁻ y, Hr (Collection.undo y.2 y.1).1
          ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V).toReal) +
        (1 + 1/ε) * (κ ^ 2 * (cu * ∑ o : g.Y, residualRemoval D h u₀ (some o) f V)) ∧
      (derivative (fun q => (projectedTest D h f q).im) V w) ^ 2 ≤
        (1 + ε) * (m * (∫⁻ y, Hi (Collection.undo y.2 y.1).1
          ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V).toReal) +
        (1 + 1/ε) * (κ ^ 2 * (cu * ∑ o : g.Y, residualRemoval D h u₀ (some o) f V)) := by
  have F := historyFacts hd hin
  have := F.finite
  obtain ⟨κr, hs, hkr, hjoint, hpush⟩ := transport hd hin V ν hmarg
  have := hs
  rw [hjoint] at hYm htan hMi hMle
  have hchart : h.chart = {r | r.1 ∈ chart D.tests.τ} := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hstep, -⟩ := hin
    exact hstep.2.2.2.1
  have hν1 : ∀ᵐ z ∂ν, z.2.1 ∈ chart D.tests.τ := by
    have h1 := ae_chart_residual (D := D) V
    rw [← hmarg] at h1
    exact ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable h1
  obtain ⟨z₀, hz₀⟩ := hν1.exists
  have hr₀ : ((z₀.2.1, V) : State g.X g.Y (d+1)) ∈ h.chart := by
    rw [hchart]
    exact hz₀
  -- the derivative of the average
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (historyMean h f ∘ splitState))
      (ambientChart (splitState ⁻¹'
        {r : State g.X g.Y (d+1) | r.1 ∈ chart D.tests.τ})) := by
    rw [← hchart]
    exact (hblock _ hr₀).2.1
  have hZ0 : ∀ q : Config g.X (d+1), q ∈ chart D.tests.τ → ∀ V', 0 ≤ D.Z (q, V') := by
    intro q hq V'
    obtain ⟨-, -, -, -, -, hZ, -⟩ := hin
    rw [hZ]
    exact zero_le_one.trans (F.law _ (hchart.symm ▸ hq)).1
  have hpos : ∀ V' ∈ chart D.tests.τ,
      0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V' :=
    fun V' hV' => (residual_facts hd hin V' hV').2.1
  have hP (L : ℂ →L[ℝ] ℝ) := derivative_projected (A := regularData hd hin)
    (G := historyMean h f) (by omega : 0 < d+1) rfl hG hZ0 hpos hV w ν hmarg hder L
  set Dz : Ω × Grad.SpinVelocity g d → ℂ := fun z =>
    fderiv ℝ (normalizedExtension (historyMean h f ∘ splitState))
      (Bg.ambientConfig (joinState ((z.2.1, V) : State g.X g.Y (d+1)))) (Sum.elim z.2.2 w)
    with hDz
  have hDi : Integrable Dz ν := by
    have h1 : Integrable (fun z => (Dz z).re) ν := (hP Complex.reCLM).1
    have h2 : Integrable (fun z => (Dz z).im) ν := (hP Complex.imCLM).1
    have h3 : Integrable (fun z => ((Dz z).re : ℂ) + ((Dz z).im : ℂ) * Complex.I) ν :=
      h1.ofReal.add (h2.ofReal.mul_const _)
    exact h3.congr (.of_forall fun z => Complex.re_add_im _)
  -- the removal forms
  have hrm0 (o : g.Y) (r : State g.X g.Y (d+1)) : 0 ≤ historyRemoval h u₀ (some o) f r :=
    gradHistoryRemoval_nonneg h u₀ (some o) f r
  have hm2 : Measurable (fun z : Ω × Grad.SpinVelocity g d => z.2.1) :=
    measurable_fst.comp measurable_snd
  have hRm (o : g.Y) : Integrable (fun q => historyRemoval h u₀ (some o) f (q, V))
      (ν.map (fun z => z.2.1)) := by
    rw [hmarg]
    exact removal_integrable hd hin u₀ hu₀ f hf hfs V hV o
  have hRi (o : g.Y) : Integrable (fun z => historyRemoval h u₀ (some o) f (z.2.1, V)) ν :=
    (hRm o).comp_aemeasurable hm2.aemeasurable
  have hRe (o : g.Y) : ∫ z, historyRemoval h u₀ (some o) f (z.2.1, V) ∂ν =
      residualRemoval D h u₀ (some o) f V := by
    unfold residualRemoval
    rw [← hmarg, integral_map hm2.aemeasurable (hRm o).aestronglyMeasurable]
  -- the score term
  have hS : ∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t →
      ‖Dz z - ∫ γ, fderiv ℝ (normalizedExtension f)
          (Bg.ambientConfig (Collection.undo γ (z.2.1, V)).1)
          (gradUndoVelocity h (z.2.1, V) γ (Sum.elim z.2.2 w)) ∂κr z‖ ≤
        κ * ((t * countSq (Sum.elim z.2.2 w) +
          (∑ o, historyRemoval h u₀ (some o) f (z.2.1, V)) / t) / 2) := by
    filter_upwards [hν1, htanν] with z hz htz t ht
    have hr : ((z.2.1, V) : State g.X g.Y (d+1)) ∈ h.chart := by
      rw [hchart]
      exact hz
    have htj : Tangent (joinState ((z.2.1, V) : State g.X g.Y (d+1))) (Sum.elim z.2.2 w) := by
      intro x
      cases x with
      | inl x => exact htz x
      | inr y => exact hw y
    have : IsProbabilityMeasure (h.π ∅ (z.2.1, V)) := (F.law _ hr).2.1
    obtain ⟨hmem, -, hb⟩ := hblock _ hr
    have he := (hb _ htj).1
    have hsub : Dz z - ∫ γ, fderiv ℝ (normalizedExtension f)
          (Bg.ambientConfig (Collection.undo γ (z.2.1, V)).1)
          (gradUndoVelocity h (z.2.1, V) γ (Sum.elim z.2.2 w)) ∂κr z =
        histCov (h.π ∅ (z.2.1, V))
          (fun Γ => (∑ x, h.score ∅ (z.2.1, V) x (Sum.elim z.2.2 w x) Γ : ℝ))
          (historyTest h f (z.2.1, V)) := by
      rw [hkr]
      exact sub_eq_of_eq_add' he
    rw [hsub]
    refine score_bound h _ _ hmem (hsc _ hr) _ _ (fun o => hrm0 o _) hκ.le ht fun o => ?_
    have htb : Tangent (joinState ((z.2.1, V) : State g.X g.Y (d+1)))
        (blockPart h o (Sum.elim z.2.2 w)) := by
      intro x
      unfold blockPart
      split
      · exact htj x
      · exact inner_zero_right _
    rw [← mul_assoc]
    exact (hb _ htb).2 o fun x hx => by simp [blockPart, hx]
  -- the velocity term
  have hu : Measurable (fun y : State g.X g.Y (d+1) × h.Collection =>
      (Collection.undo y.2 y.1).1) := by
    obtain ⟨-, -, -, -, -, -, -, -, hprop, -⟩ := hin
    exact (HistorySiteOmission.measurable_collection_undo hprop.normalized).fst
  have hcm : MeasurableSet (chart D.tests.τ : Set (Config g.X (d+1))) :=
    (CompactLocalCentres.isOpen_chart _).measurableSet
  have hXc' : ∀ᵐ p ∂(ν ⊗ₘ κr), (Collection.undo p.2 (p.1.2.1, V)).1 ∈ chart D.tests.τ := by
    set I : Config g.X (d+1) → ℝ≥0∞ := (chart D.tests.τ)ᶜ.indicator 1 with hI
    have hIm : Measurable I := measurable_one.indicator hcm.compl
    have h1 : (∫⁻ y, I (Collection.undo y.2 y.1).1
        ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V) = 0 := by
      refine (lintegral_congr_ae (hXc.mono fun y hy => ?_)).trans lintegral_zero
      exact indicator_of_notMem (notMem_compl_iff.mpr hy) _
    have h2 : ∫⁻ p, I (Collection.undo p.2 (p.1.2.1, V)).1 ∂(ν ⊗ₘ κr) = 0 :=
      (hpush (fun y => I (Collection.undo y.2 y.1).1) (hIm.comp hu)).symm.trans h1
    have h3 : Measurable (fun p : (Ω × Grad.SpinVelocity g d) × h.Collection =>
        I (Collection.undo p.2 (p.1.2.1, V)).1) := hIm.comp hXm
    filter_upwards [(lintegral_eq_zero_iff h3).1 h2] with p hp
    by_contra hn
    rw [Pi.zero_apply, hI, indicator_of_mem (mem_compl hn)] at hp
    exact one_ne_zero hp
  have hamb : Measurable (fun q : Config g.X (d+1) => Bg.ambientConfig q) :=
    Measurable.of_eval fun x => measurable_subtype_coe.comp (measurable_pi_apply x)
  have hWm : AEStronglyMeasurable (fun p : (Ω × Grad.SpinVelocity g d) × h.Collection =>
      fderiv ℝ (normalizedExtension f)
        (Bg.ambientConfig (Collection.undo p.2 (p.1.2.1, V)).1)
        (gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w))) (ν ⊗ₘ κr) := by
    have h1 : Measurable (fun p : (Ω × Grad.SpinVelocity g d) × h.Collection =>
        fderiv ℝ (normalizedExtension f)
          (Bg.ambientConfig (Collection.undo p.2 (p.1.2.1, V)).1)) :=
      (measurable_fderiv ℝ (normalizedExtension f)).comp (hamb.comp hXm)
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      h1.aestronglyMeasurable hYm.aestronglyMeasurable
  have hderf (L : ℂ →L[ℝ] ℝ) (H : Config g.X (d+1) → ℝ≥0∞)
      (hHv : ∀ q ∈ chart D.tests.τ, H q = ENNReal.ofReal
        (dualSq q (metric Kvel W q) (derivative (fun q => L (f q)) q).toLinearMap)) :
      ∀ᵐ p ∂(ν ⊗ₘ κr), (L (fderiv ℝ (normalizedExtension f)
          (Bg.ambientConfig (Collection.undo p.2 (p.1.2.1, V)).1)
          (gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w)))) ^ 2 ≤
        (H (Collection.undo p.2 (p.1.2.1, V)).1).toReal *
          metric Kvel W (Collection.undo p.2 (p.1.2.1, V)).1
            (gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w)) := by
    filter_upwards [hXc', htan] with p hp ht
    set q := (Collection.undo p.2 (p.1.2.1, V)).1 with hq
    set v := gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w) with hv
    have he : derivative (fun q => L (f q)) q v =
        L (fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) v) := by
      unfold derivative
      have hne : normalizedExtension (fun q => L (f q)) = L ∘ normalizedExtension f := by
        funext x
        simp only [Function.comp_apply]
        unfold normalizedExtension
        split
        · rfl
        · exact (map_zero L).symm
      have hdf : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig q) :=
        (hfs.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _
          (CompactLocalCentres.isOpen_chart _)).mem_nhds
            (CompactMinimumTools.chart_ambient_coe _ hp))).differentiableAt (by simp)
      rw [hne, (L.hasFDerivAt.comp _ hdf.hasFDerivAt).fderiv]
      rfl
    rw [← he, hHv q hp, ENNReal.toReal_ofReal (gradDual_nonneg _ _ _)]
    exact sq_le_dualSq_mul Kvel W q (hWco q hp) (derivative (fun q => L (f q)) q).toLinearMap
      v ht
  have hM0 : ∀ᵐ p ∂(ν ⊗ₘ κr), 0 ≤ metric Kvel W (Collection.undo p.2 (p.1.2.1, V)).1
      (gradUndoVelocity h (p.1.2.1, V) p.2 (Sum.elim p.1.2.2 w)) := by
    filter_upwards [hXc', htan] with p hp ht
    exact (div_nonneg (countSq_nonneg _) zero_le_two).trans (hWco _ hp _ ht)
  have hHr' : ∫⁻ p, Hr (Collection.undo p.2 (p.1.2.1, V)).1 ∂(ν ⊗ₘ κr) =
      ∫⁻ y, Hr (Collection.undo y.2 y.1).1
        ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V :=
    (hpush (fun y => Hr (Collection.undo y.2 y.1).1) (hHr.comp hu)).symm
  have hHi' : ∫⁻ p, Hi (Collection.undo p.2 (p.1.2.1, V)).1 ∂(ν ⊗ₘ κr) =
      ∫⁻ y, Hi (Collection.undo y.2 y.1).1
        ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V :=
    (hpush (fun y => Hi (Collection.undo y.2 y.1).1) (hHi.comp hu)).symm
  have key := direction_estimate ν κr _ hWm _ hMi hM0
    (fun p => Hr (Collection.undo p.2 (p.1.2.1, V)).1)
    (fun p => Hi (Collection.undo p.2 (p.1.2.1, V)).1) (hHr.comp hXm) (hHi.comp hXm)
    (hHr' ▸ hHrf) (hHi' ▸ hHif) (hderf Complex.reCLM Hr hHrv) (hderf Complex.imCLM Hi hHiv)
    Dz hDi (fun z => countSq (Sum.elim z.2.2 w))
    (fun z => ∑ o, historyRemoval h u₀ (some o) f (z.2.1, V)) hcui
    (integrable_finsetSum _ fun o _ => hRi o) (fun _ => countSq_nonneg _)
    (fun z => Finset.sum_nonneg fun o _ => hrm0 o _) hκ hS hε hMle hcu
    (le_of_eq ((integral_finsetSum _ fun o _ => hRi o).trans
      (Finset.sum_congr rfl fun o _ => hRe o)))
  rw [hHr', hHi'] at key
  have e1 : derivative (fun q => (projectedTest D h f q).re) V w = ∫ z, (Dz z).re ∂ν :=
    (hP Complex.reCLM).2
  have e2 : derivative (fun q => (projectedTest D h f q).im) V w = ∫ z, (Dz z).im ∂ν :=
    (hP Complex.imCLM).2
  rw [e1, e2]
  exact key

end

end SigmaModel.GradProjectionDirect
