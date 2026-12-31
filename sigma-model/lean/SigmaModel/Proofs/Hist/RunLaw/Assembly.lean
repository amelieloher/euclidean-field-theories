module

public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.RunLaw.Recovery

/-!
# `HistoryRunLaw.Stmt` from `HistoryInterleaving.Stmt` (u.hist.termination, P2:L1781, L1823–1833)

The incoming law is a probability on the input support; above each of its points the density of
the words has mass one.  The order of the components in the recovery of the initial state is
`HistoryInterleaving` (P2:L1835–1839).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryRunLaw

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
private theorem measurable_inWeight (h : RuleProperties d C P c₀ cPath) :
    Measurable d.inWeight := by
  classical
  unfold StepData.inWeight
  refine Measurable.ite h.domains.1.measurableSet ?_ measurable_const
  exact ((measurable_const.mul h.energy.1).exp).mul
    (Finset.measurable_prod _ fun z _ => (h.cutoff z).1)

omit [DecidableEq X] [DecidableEq Y] in
private theorem isProbability_input (h : RuleProperties d C P c₀ cPath) :
    IsProbabilityMeasure d.input := by
  classical
  have h0 : ∀ r, 0 ≤ d.inWeight r := by
    intro r
    unfold StepData.inWeight
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun z _ => ((h.cutoff z).2.2 r).1)
    · exact le_rfl
  have hm : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ =
      ENNReal.ofReal (∫ r, d.inWeight r ∂d.area) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal h.normalizer.1 (Filter.Eventually.of_forall h0)]
  refine ⟨?_⟩
  unfold StepData.input normalize
  rw [Measure.smul_apply, smul_eq_mul, hm]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h.normalizer.2).ne' ENNReal.ofReal_ne_top

omit [DecidableEq X] [DecidableEq Y] in
private theorem ae_input_mem (h : RuleProperties d C P c₀ cPath) :
    ∀ᵐ r ∂d.input, r ∈ d.inputSupport := by
  unfold StepData.input normalize
  refine Measure.ae_smul_measure ?_ _
  refine (ae_withDensity_iff (measurable_inWeight h).ennreal_ofReal).mpr
    (Filter.Eventually.of_forall fun r hr => ?_)
  exact subset_closure (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hr))

/-- A function of the initial state and the word is measurable if it is so on every shape. -/
private theorem measurable_state_word {ι α γ : Type*} [Countable ι] {M : ι → Type*}
    [∀ i, MeasurableSpace (M i)] [MeasurableSpace α] [MeasurableSpace γ]
    (G : (Σ i, M i) → α → γ) (h : ∀ i, Measurable fun q : M i × α => G ⟨i, q.1⟩ q.2) :
    Measurable fun z : α × (Σ i, M i) => G z.2 z.1 := by
  have h' : Measurable fun q : (Σ i, M i) × α => G q.1 q.2 :=
    MovesMixture.measurable_sigma_prod h
  exact h'.comp measurable_swap

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem measurable_forwardDensity (hr : ∀ j, (d.rules j).Normalized)
    (F : Finset (J × ℕ)) :
    Measurable fun z : State X Y n × d.Word => ENNReal.ofReal (d.forwardDensity F z.1 z.2) :=
  measurable_state_word (M := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s)
    (fun g r => ENNReal.ofReal (d.forwardDensity F r g))
    fun s => measurable_forwardDensity_shape hr F s

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem sFinite_wordReference (hr : ∀ j, (d.rules j).Normalized) :
    SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
  have hm : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsProbabilityMeasure (markReference (rules := d.rules) s i) := fun s i =>
    isProbability_markRef hr (s.2.2 i).1 (s.2.2 i).2
  have : ∀ s : Shape J d.budget, SFinite
      (((Measure.pi fun _ : s.1 => priorityReference).prod
        (Measure.pi (markReference (rules := d.rules) s))).map
          (Sigma.mk (β := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s) s)) := by
    intro s
    have := hm s
    infer_instance
  unfold wordReference
  infer_instance

/-- u.hist.termination, P2:L1781, L1823–1833, given the recovery in any order (L1835–1839). -/
theorem _root_.SigmaModel.HistoryRunLaw.proof_of (h₁ : HistoryInterleaving.Stmt) :
    HistoryRunLaw.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcP R hR _ X Y J _ _ _ _ _ _ d hd hs F
  have hr := hd.normalized
  have hin := isProbability_input hd
  have := sFinite_wordReference (d := d) hr
  let ν : Measure d.Word := wordReference.restrict (fullWords d)
  let f : State X Y n × d.Word → ℝ≥0∞ := fun z => ENNReal.ofReal (d.forwardDensity F z.1 z.2)
  have hf : Measurable f := measurable_forwardDensity hr F
  have hlaw : d.runLaw F = (d.input.prod ν).withDensity f := rfl
  have hmass : ∀ᵐ r ∂d.input, ∫⁻ g, f (r, g) ∂ν = 1 := by
    filter_upwards [ae_input_mem hd] with r hr'
    exact lintegral_fullWords hr F r (attempts_le_budget hd hr')
  have hfst : (d.runLaw F).map Prod.fst = d.input := by
    refine Measure.ext fun E hE => ?_
    have he : (Prod.fst ⁻¹' E : Set (State X Y n × d.Word)) = E ×ˢ Set.univ :=
      (Set.prod_univ).symm
    rw [Measure.map_apply measurable_fst hE, hlaw,
      withDensity_apply _ (measurable_fst hE), he, ← Measure.prod_restrict,
      Measure.restrict_univ, lintegral_prod _ hf.aemeasurable,
      lintegral_congr_ae (ae_restrict_of_ae hmass), setLIntegral_one]
  have hprob : IsProbabilityMeasure (d.runLaw F) := by
    refine ⟨?_⟩
    have := congrArg (fun μ : Measure (State X Y n) => μ Set.univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using this
  have hae : ∀ᵐ z ∂d.runLaw F, z.1 ∈ d.inputSupport ∧ z.2.Valid ∧
      z.2.1.1 = Finset.univ ∧ SupportedWord z.1 z.2.attempts := by
    rw [hlaw]
    refine (ae_withDensity_iff hf).mpr ?_
    have h1 : ∀ᵐ z ∂d.input.prod ν, z.1 ∈ d.inputSupport :=
      Measure.quasiMeasurePreserving_fst.ae (ae_input_mem hd)
    have h2 : ∀ᵐ z ∂d.input.prod ν, z.2 ∈ fullWords d :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_fullWords)
    filter_upwards [h1, h2] with z hz₁ hz₂ hz
    refine ⟨hz₁, hz₂.1, hz₂.2, supportedWord_of_runDens (F := F) (c := fun _ => 0) ?_⟩
    rwa [← ofReal_forwardDensity hr]
  refine ⟨hprob, hae, hfst, measurable_finish hr, ?_⟩
  filter_upwards [hae] with z hz
  obtain ⟨hzin, hv, hu, hsup⟩ := hz
  obtain ⟨hh, hundo⟩ := h₁ n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hd hs z.2 hv hu
  exact ⟨collection_valid hd hzin z.2 hv hsup hh, hundo z.1⟩

end SigmaModel.HistoryRunLaw
