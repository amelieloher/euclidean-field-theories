module

public import SigmaModel.Proofs.Hist.TerminalData.Tests
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Compact.Truncation.Smoothness
public import SigmaModel.Proofs.Reflection.Neighbour.Local

/-!
# The energy and the incoming weight of the last stage, for `HistoryTerminalData`
(P2:L1463–1469, L1510–1512, L1760, L1876–1878)

The energy is `U + V` on the chart and zero off it. The incoming weight is supported in
`Ecut ≤ 3 T`, so it is bounded although `U` is only smooth on the open chart.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.HistoryTerminalData

variable {R n : ℕ} [NeZero R] {t : Tests} {U : Config (Site R R) n → ℝ} {b : ℝ}
  {rules : Bond R → MoveRule (Site R R) Empty (Site R R) id noObs n} {E : PathEquivs rules}
  {budget cap : ℕ}

theorem energy_of_mem {r : State (Site R R) Empty n} (hr : r.1 ∈ chart t.τ) :
    (terminalData t U b rules E budget cap).energy r = spinEnergy t U r.1 :=
  ite_eq_left hr

theorem continuousOn_spinEnergy (hn : 3 ≤ n) (hR : 3 ≤ R) (ht : t.Valid)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart t.τ))) :
    ContinuousOn (spinEnergy t U) (chart t.τ) := by
  have hco : Continuous (fun q : Config (Site R R) n => fun x => (q x : Amb n)) := by fun_prop
  have h1 : ContinuousOn U (chart t.τ) :=
    (hU.continuousOn.comp hco.continuousOn
      fun q hq => CompactLocalCentres.ambientChart_coe _ q hq).congr
      fun q _ => (CompactLocalCentres.normalizedExtension_coe U q).symm
  have hV := (((CompactTestSmoothness.proof t ht).2 R n hR hn).1).continuousOn
  have h2 : ContinuousOn (t.V : Config (Site R R) n → ℝ) (chart t.τ) :=
    (hV.comp hco.continuousOn
      fun q _ => CompactLocalCentres.ambientChart_coe _ q (Set.mem_univ _)).congr
      fun q _ => (CompactLocalCentres.normalizedExtension_coe t.V q).symm
  exact h1.add h2

theorem measurableSet_chartState :
    MeasurableSet {r : State (Site R R) Empty n | r.1 ∈ chart t.τ} :=
  ((CompactLaws.isOpen_chart t.τ).preimage continuous_fst).measurableSet

theorem measurable_energy (hn : 3 ≤ n) (hR : 3 ≤ R) (ht : t.Valid)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart t.τ))) :
    Measurable (terminalData t U b rules E budget cap).energy := by
  classical
  have h : ContinuousOn (fun r : State (Site R R) Empty n => spinEnergy t U r.1)
      {r | r.1 ∈ chart t.τ} :=
    (continuousOn_spinEnergy hn hR ht hU).comp continuous_fst.continuousOn fun _ h => h
  exact h.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
    measurableSet_chartState

theorem smoothOn_energy (hn : 3 ≤ n) (hR : 3 ≤ R) (ht : t.Valid)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart t.τ))) :
    SmoothOn (terminalData t U b rules E budget cap).energy
      (terminalData t U b rules E budget cap).chart := by
  have hV := ((CompactTestSmoothness.proof t ht).2 R n hR hn).1
  have hsum : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (spinEnergy t U))
      (ambientChart (chart t.τ)) := by
    have hsub : ambientChart (chart t.τ) ⊆
        (ambientChart Set.univ : Set (Site R R → Amb n)) :=
      fun v ⟨hv, _⟩ => ⟨hv, Set.mem_univ _⟩
    have h := hU.add (hV.mono hsub)
    refine h.congr fun v hv => ?_
    obtain ⟨hv0, -⟩ := hv
    simp [normalizedExtension, hv0, spinEnergy]
  let L : ((Site R R ⊕ Empty) → Amb n) →L[ℝ] (Site R R → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (Sum.inl x)
  have hmaps : Set.MapsTo L
      (ambientChart (splitState ⁻¹' (terminalData t U b rules E budget cap).chart))
      (ambientChart (chart t.τ)) :=
    fun v ⟨hv, hm⟩ => ⟨fun x => hv (Sum.inl x), hm⟩
  refine (hsum.comp L.contDiff.contDiffOn hmaps).congr fun v hv => ?_
  obtain ⟨hv0, hm⟩ := hv
  have hv1 : ∀ x, L v x ≠ 0 := fun x => hv0 (Sum.inl x)
  rw [Function.comp_apply, normalizedExtension, normalizedExtension, dite_eq_left hv0,
    dite_eq_left hv1]
  exact energy_of_mem hm

theorem inWeight_nonneg (r : State (Site R R) Empty n) :
    0 ≤ (terminalData t U b rules E budget cap).inWeight r := by
  classical
  unfold StepData.inWeight
  split_ifs
  · refine mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun z _ => ?_)
    rcases z with x | x
    · exact (t.cut.bounds _).1
    · exact x.elim
  · exact le_rfl

/-- Where the incoming weight is nonzero the energy level is at most `3 T`. -/
theorem Ecut_le_of_inWeight_ne (hg : CutoffGuards (R := R) (n := n) t)
    {r : State (Site R R) Empty n}
    (h : (terminalData t U b rules E budget cap).inWeight r ≠ 0) :
    Ecut t.rate r.1 ≤ 3 * t.T := by
  classical
  refine Ecut_le_of_chi_ne hg fun x hx => h ?_
  unfold StepData.inWeight
  split_ifs
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (Sum.inl x)) hx)
  · rfl

theorem inputSupport_subset (hg : CutoffGuards (R := R) (n := n) t) :
    (terminalData t U b rules E budget cap).inputSupport ⊆
      {r | Ecut t.rate r.1 ≤ 3 * t.T} :=
  closure_minimal (fun _ hr => Ecut_le_of_inWeight_ne hg (ne_of_gt hr))
    ((isClosed_Ecut_le t.rate (3 * t.T)).preimage continuous_fst)

theorem measurable_cutoff (z : Site R R ⊕ Empty) :
    Measurable ((terminalData t U b rules E budget cap).cutoff z) := by
  rcases z with x | x
  · exact ((continuous_chi t x).comp continuous_fst).measurable
  · exact x.elim

theorem measurable_inWeight (hn : 3 ≤ n) (hR : 3 ≤ R) (ht : t.Valid)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart t.τ))) :
    Measurable (terminalData t U b rules E budget cap).inWeight := by
  classical
  refine Measurable.ite measurableSet_chartState ?_ measurable_const
  exact ((measurable_energy hn hR ht hU).const_mul _).exp.mul
    (Finset.measurable_prod _ fun z _ => measurable_cutoff z)

/-- The incoming weight is bounded, integrable and has positive mass. -/
theorem normalizer (hn : 3 ≤ n) (hR : 3 ≤ R) (hg : CutoffGuards (R := R) (n := n) t)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart t.τ))) :
    Integrable (terminalData t U b rules E budget cap).inWeight
      (terminalData t U b rules E budget cap).area ∧
    0 < ∫ r, (terminalData t U b rules E budget cap).inWeight r
      ∂(terminalData t U b rules E budget cap).area := by
  classical
  set d := terminalData t U b rules E budget cap with hd
  have ht : t.Valid := hg.1
  have hT : 0 < t.T := ht.2.2.2.2.2.2.2.1
  have hn0 : 0 < n := by omega
  have := isProbabilityMeasure_sphUnif hn0
  have := ReflectionNeighbour.sphUnif_openPos hn0
  have h1 : IsProbabilityMeasure (productUnif (Site R R) n) := by
    unfold productUnif; infer_instance
  have h2 : IsProbabilityMeasure (productUnif Empty n) := by
    unfold productUnif; infer_instance
  have h3 : (productUnif (Site R R) n).IsOpenPosMeasure := by
    unfold productUnif; infer_instance
  have h4 : (productUnif Empty n).IsOpenPosMeasure := by
    unfold productUnif; infer_instance
  have harea : d.area = (productUnif (Site R R) n).prod (productUnif Empty n) := rfl
  have hfin : IsFiniteMeasure d.area := by rw [harea]; infer_instance
  have hpos : d.area.IsOpenPosMeasure := by rw [harea]; infer_instance
  have hK : IsCompact {r : State (Site R R) Empty n | Ecut t.rate r.1 ≤ 3 * t.T} :=
    ((isClosed_Ecut_le t.rate (3 * t.T)).preimage continuous_fst).isCompact
  have hexp : ContinuousOn (fun r : State (Site R R) Empty n =>
      Real.exp (-b * spinEnergy t U r.1)) {r | Ecut t.rate r.1 ≤ 3 * t.T} := by
    refine (ContinuousOn.comp (continuousOn_spinEnergy hn hR ht hU) continuous_fst.continuousOn
      fun r (hr : Ecut t.rate r.1 ≤ 3 * t.T) => ?_).const_mul _ |>.rexp
    exact mem_chart_of_Ecut_le hg (by linarith)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hexp
  have hbound : ∀ r, ‖d.inWeight r‖ ≤ max M 0 := by
    intro r
    by_cases h0 : d.inWeight r = 0
    · rw [h0, norm_zero]; exact le_max_right _ _
    have hE := Ecut_le_of_inWeight_ne hg h0
    have hc : r.1 ∈ chart t.τ := mem_chart_of_Ecut_le hg (by linarith)
    rw [Real.norm_of_nonneg (inWeight_nonneg r)]
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ ((le_abs_self _).trans (hM r hE))
    have he : d.inWeight r = Real.exp (-b * spinEnergy t U r.1) * ∏ z, d.cutoff z r := by
      rw [← energy_of_mem (b := b) (rules := rules) (E := E) (budget := budget) (cap := cap) hc]
      exact ite_eq_left (show r ∈ d.chart from hc)
    rw [he]
    refine mul_le_of_le_one_right (Real.exp_nonneg _) (Finset.prod_le_one₀ (fun z _ => ?_)
      fun z _ => ?_)
    · rcases z with x | x
      · exact (t.cut.bounds _).1
      · exact x.elim
    · rcases z with x | x
      · exact (t.cut.bounds _).2
      · exact x.elim
  have hint : Integrable d.inWeight d.area :=
    Integrable.of_bound (measurable_inWeight hn hR ht hU).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall hbound)
  refine ⟨hint, (integral_pos_iff_support_of_nonneg (fun r => inWeight_nonneg r) hint).2 ?_⟩
  set O : Set (State (Site R R) Empty n) := {r | Ecut t.rate r.1 < t.T} with hO
  have hOo : IsOpen O := (isOpen_Ecut_lt t.rate t.T).preimage continuous_fst
  have : Nonempty (Sph n) := by
    have : Nontrivial (Amb n) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn0)
    exact (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have hOn : O.Nonempty := by
    obtain ⟨s⟩ := this
    refine ⟨(fun _ => s, noObservation), (Ecut_lt_iff _ _ _).2 fun x => ?_⟩
    have h0 : weightedEnergy t.rate (fun _ : Site R R => s) x = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [chord, sub_self, norm_zero, Real.zero_rpow (by norm_num [Compact.p]), mul_zero]
    change weightedEnergy t.rate (fun _ : Site R R => s) x < t.T
    rw [h0]
    exact hT
  refine (hOo.measure_pos d.area hOn).trans_le (measure_mono fun r hr => ?_)
  have hE : Ecut t.rate r.1 < t.T := hr
  have hc : r ∈ d.chart := mem_chart_of_Ecut_le hg (by linarith)
  have he : d.inWeight r = Real.exp (-d.b * d.energy r) * ∏ z, d.cutoff z r := ite_eq_left hc
  rw [Function.mem_support, he]
  refine mul_ne_zero (Real.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun z _ => ?_)
  rcases z with x | x
  · change t.χ r.1 x ≠ 0
    rw [chi_eq_one hg hE x]
    exact one_ne_zero
  · exact x.elim

end SigmaModel.HistoryTerminalData
