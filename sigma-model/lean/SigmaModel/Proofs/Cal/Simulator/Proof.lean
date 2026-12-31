module

public import SigmaModel.Proofs.Cal.Simulator.ScriptLaw

/-!
# The law of the seeded restricted simulator, P2:L4633–4635

The unique valid candidate partitions each run by word shape. Summing the
candidate densities gives the specified restricted-run law.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.CalSimulator

open Compact Hist HistorySupportedReconstruction HistoryRestrictedRun

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

abbrev validWords (d : StepData X Y (Site R R) J n) (S : Finset J) :=
  {g : d.Word | g.Valid ∧ g.1.1 = S}

omit [DecidableEq X] [DecidableEq Y] in
theorem ae_positive_input (hd : RuleProperties d C P c₀ cPath) :
    ∀ᵐ r ∂d.input, 0 < d.inWeight r := by
  classical
  have hw : Measurable d.inWeight := by
    unfold StepData.inWeight
    exact (((measurable_const.mul hd.energy.1).exp).mul
      (Finset.measurable_prod _ fun z _ => (hd.cutoff z).1)).ite
      hd.domains.1.measurableSet measurable_const
  unfold StepData.input normalize
  refine Measure.ae_smul_measure ((ae_withDensity_iff hw.ennreal_ofReal).mpr ?_) _
  exact ae_of_all _ fun _ h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem sFinite_word_reference (hn : ∀ j, (d.rules j).Normalized) :
    SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
  have h (s : Shape J d.budget) (i : Fin s.2.1.val) :
      IsProbabilityMeasure (markReference (rules := d.rules) s i) :=
    HistoryRunLaw.isProbability_markRef hn _ _
  have hS (s : Shape J d.budget) : SFinite (shapeReference d s) := by
    have := h s
    unfold shapeReference
    infer_instance
  change SFinite (Measure.sum fun s : Shape J d.budget =>
    (shapeReference d s).map (Sigma.mk s))
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
theorem lintegral_simulator (hd : RuleProperties d C P c₀ cPath)
    (S : Finset J) (r : State X Y n) (hr : 0 < d.inWeight r)
    (H : d.Word → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ u, H (simulator d C S (r,u)) ∂Cal.seedLaw d =
      ∫⁻ g in validWords d S, ENNReal.ofReal (d.forwardDensity ∅ r g) * H g ∂wordReference := by
  classical
  let W := validWords d S
  have hW : MeasurableSet W := HistoryRestrictedRun.measurableSet_valid S
  let F (g : d.Word) := ENNReal.ofReal (d.forwardDensity ∅ r g)
  let test (s : Shape J d.budget) (x : (s.1 → ℝ) × Marks d.rules s) :=
    W.indicator H (⟨s,x⟩ : d.Word)
  have ht (s : Shape J d.budget) : Measurable (test s) :=
    (hH.indicator hW).comp (measurable_sigmaMk' s)
  have hflag (s : Shape J d.budget) (p : s.1 → ℝ) (x : Marks d.rules s)
      (hx : ¬ MarkOK (d := d) s x) : test s (p,x) = 0 := by
    refine indicator_of_notMem (fun h => hx ?_) _
    exact ((valid_mk s p x).mp h.1).1
  have hterm (s : Shape J d.budget) (u : Cal.Seeds d) :
      test s (candidate d C s (r,u)).2 =
        if eligible d C S s (r,u) then H (candidate d C s (r,u)) else 0 := by
    change W.indicator H (candidate d C s (r,u)) = _
    rw [indicator_apply]
    exact ite_congr (show (candidate d C s (r,u) ∈ W) = eligible d C S s (r,u) from rfl)
      (fun _ => rfl) (fun _ => rfl)
  have hsum (u : Cal.Seeds d) :
      H (simulator d C S (r,u)) = ∑ s, test s (candidate d C s (r,u)).2 := by
    have htrace : HasTrace d C S (r,u) := seedTrace_exists hd (subset_closure hr) S u
    obtain ⟨s, hs, hsim⟩ := trace_eligible htrace
    rw [Finset.sum_eq_single s]
    · rw [hterm s u, ite_eq_left hs, hsim]
    · intro t _ hts
      rw [hterm t u, ite_eq_right]
      intro h
      exact hts (congrArg Sigma.fst ((eligible_trace h).2.symm.trans hsim))
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hmeas (s : Shape J d.budget) :
      Measurable fun u => test s (candidate d C s (r,u)).2 :=
    (hH.indicator hW).comp ((measurable_candidate hd.normalized s).comp measurable_prodMk_left)
  have htest (g : d.Word) : W.indicator (fun g => F g * H g) g =
      F g * W.indicator H g := by
    by_cases h : g ∈ W
    · simp [h]
    · simp [h]
  change _ = ∫⁻ g in W, F g * H g ∂wordReference
  rw [← lintegral_indicator hW, lintegral_congr hsum,
    lintegral_finsetSum _ (fun s _ => hmeas s)]
  change _ = ∫⁻ g, W.indicator (fun g => F g * H g) g ∂Measure.sum
    (fun s : Shape J d.budget => (shapeReference d s).map (Sigma.mk s))
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lintegral_candidate hd s r (test s) (ht s) (hflag s),
    (measurableEmbedding_sigmaMk s).lintegral_map]
  exact lintegral_congr fun y => (htest (⟨s,y⟩ : d.Word)).symm

omit [DecidableEq X] [DecidableEq Y] in
theorem simulator_law (hd : RuleProperties d C P c₀ cPath) (S : Finset J) :
    (d.input.prod (Cal.seedLaw d)).map (fun z => (z.1, simulator d C S z)) =
      d.restrictedRunLaw S ∅ := by
  have := seedLaw_probability hd.normalized
  have := sFinite_word_reference hd.normalized
  let M (z : State X Y n × Cal.Seeds d) := (z.1, simulator d C S z)
  have hM : Measurable M := measurable_fst.prodMk (measurable_simulator hd.normalized S)
  let μ := d.input.prod (Cal.seedLaw d)
  let ν := d.input.prod (wordReference.restrict (validWords d S))
  let F (z : State X Y n × d.Word) := ENNReal.ofReal (d.forwardDensity ∅ z.1 z.2)
  have hF : Measurable F :=
    (HistoryRestrictedRun.measurable_forwardDensity hd.normalized ∅).ennreal_ofReal
  change μ.map M = ν.withDensity F
  refine Measure.ext fun B hB => ?_
  let H : State X Y n × d.Word → ℝ≥0∞ := B.indicator 1
  have hH : Measurable H := measurable_const.indicator hB
  calc
    μ.map M B = ∫⁻ z, H (M z) ∂μ := by
      rw [← lintegral_map hH hM, lintegral_indicator_one hB]
    _ = ∫⁻ z, F z * H z ∂ν := by
      refine (lintegral_prod (fun z => H (M z)) (hH.comp hM).aemeasurable).trans ?_
      refine Eq.trans ?_ (lintegral_prod (fun z => F z * H z) (hF.mul hH).aemeasurable).symm
      refine lintegral_congr_ae ?_
      filter_upwards [ae_positive_input hd] with r hr
      exact lintegral_simulator hd S r hr (fun g => H (r,g))
        (hH.comp measurable_prodMk_left)
    _ = ν.withDensity F B := by
      exact (lintegral_withDensity_eq_lintegral_mul ν hF hH).symm.trans
        (lintegral_indicator_one hB)

omit [DecidableEq X] [DecidableEq Y] in
theorem simulator_generated (hd : RuleProperties d C P c₀ cPath) :
    Cal.Simulator.Generated d (simulator d C) := by
  refine ⟨fun j r w => (outcome d C j r w).getRight?, ?_, ?_⟩
  · exact fun j r r' w h => congrArg Sum.getRight? (outcome_agree hd.locality j h w)
  · intro r hr
    exact ae_of_all _ fun u S => by
      obtain ⟨l, hl, ht⟩ := seedTrace_exists hd (subset_closure hr) S u
      let g := wordOf (budget := d.budget) S (seedPriority d u) l hl
      have hreads : ReadsSeeds d C u (fun _ => 0) r g.attempts := by
        rw [show g.attempts = l from attempts_wordOf _ _ _ _]
        exact (seedTrace_iff.mp ht).2
      rw [simulator_of_trace (z := (r,u)) hl ht]
      exact ⟨valid_wordOf_trace hl ht, rfl, fun _ hj => priority_wordOf _ _ _ hj,
        readsSeeds_word (z := (r,u)) hreads⟩

end
end SigmaModel.CalSimulator

namespace SigmaModel

open CalSimulator

/-- Seeded rejection for every restricted history run, P2:L4633–4635. -/
theorem CalSimulator.proof : CalSimulator.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath R hR _ X Y J _ _ _ _ _ _ d hd hs
  exact ⟨simulator d C,
    fun S => ⟨measurable_simulator hd.normalized S, simulator_law hd S,
      fun _ _ _ _ => simulator_local hd.locality S⟩, simulator_generated hd⟩

end SigmaModel
