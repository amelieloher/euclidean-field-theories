module

public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Compact.Laws.Density
public import SigmaModel.Proofs.Hist.Normalisation.Weights

/-!
# HistoryNormalisation (P2:L1789–1798, L1876–1878)

The collection reference is finite and gives the empty collection mass one. The weights
are measurable and bounded, since undoing supported moves does not lower the energy, so the
partition integral is finite and at least one.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel

theorem HistoryNormalisation.proof : HistoryNormalisation.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d h hs E hE
  obtain ⟨hfin, hone⟩ := HistoryNormalisation.reference_facts h
  have hw := HistoryNormalisation.measurable_weight h hs hE
  have hundo : Measurable fun p : State X Y n × d.Collection =>
      (Collection.undo p.2 p.1).1 :=
    measurable_fst.comp (HistoryNormalisation.measurable_collectionUndo
      (HistoryNormalisation.measurable_symm h))
  refine ⟨hfin, hone, hw, hundo,
    fun r _ γ => HistoryNormalisation.weight_nonneg E r γ, fun r hr => ?_⟩
  have hwr : Measurable (d.weight E r) := hw.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (d.weight E r) (d.weights E).reference := by
    have : IsFiniteMeasure (d.weights E).reference := hfin
    refine Integrable.of_bound hwr.aestronglyMeasurable
      ((C ^ d.budget * C ^ d.budget) ^ Fintype.card J) (Filter.Eventually.of_forall fun γ => ?_)
    rw [Real.norm_of_nonneg (HistoryNormalisation.weight_nonneg E r γ)]
    exact HistoryNormalisation.weight_le h E r γ
  have hempty : d.weight E r empty = 1 := by
    have hm : members (empty : d.Collection) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ => by simp [empty]
    have hl : memberList (empty : d.Collection) = [] := by
      rw [memberList, hm]
      simp
    have hz : Collection.undo (empty : d.Collection) r = r := by
      rw [Collection.undo, hl]
      rfl
    have ha : d.active E r empty := by
      refine ⟨hr, ⟨fun j g hg => ?_, fun j k g g' _ hg => ?_⟩, fun g hg => ?_⟩
      · exact (Sum.inl_ne_inr hg).elim
      · exact (Sum.inl_ne_inr hg).elim
      · rw [hl] at hg
        exact absurd hg List.not_mem_nil
    classical
    rw [StepData.weight, ite_eq_left ha, StepData.exponent, hz, hl]
    simp
  have hZ : 1 ≤ d.Z E r := by
    have : IsFiniteMeasure (d.weights E).reference := hfin
    have hm : MeasurableSet ({empty} : Set d.Collection) := by
      have e : ({empty} : Set d.Collection) =
          Set.univ.pi fun _ => Set.range (Sum.inl : Unit → Unit ⊕ d.Word) := by
        ext γ
        simp only [Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_range, funext_iff, empty]
        exact forall_congr' fun j => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
      rw [e]
      exact MeasurableSet.univ_pi fun _ => measurableSet_range_inl
    have hle : ∫ γ, Set.indicator {empty} (1 : d.Collection → ℝ) γ ∂(d.weights E).reference ≤
        ∫ γ, d.weight E r γ ∂(d.weights E).reference := by
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hm) hint fun γ => ?_
      by_cases hγ : γ ∈ ({empty} : Set d.Collection)
      · rw [Set.indicator_of_mem hγ, Set.mem_singleton_iff.1 hγ, hempty]
        rfl
      · rw [Set.indicator_of_notMem hγ]
        exact HistoryNormalisation.weight_nonneg E r γ
    rw [integral_indicator_one hm] at hle
    have h1 : (d.weights E).reference.real {empty} = 1 := by
      change (collectionReference (rules := d.rules) (budget := d.budget) d.cap).real
        {empty} = 1
      rw [measureReal_def, hone, ENNReal.toReal_one]
    rw [h1] at hle
    exact hle
  refine ⟨hint, hZ, ?_, ?_⟩
  · exact probability_withDensity_integral hint
      (Filter.Eventually.of_forall fun γ => HistoryNormalisation.weight_nonneg E r γ)
      (zero_lt_one.trans_le hZ)
  · have hd : Measurable fun γ => ENNReal.ofReal (d.weight E r γ / d.Z E r) :=
      (hwr.div_const _).ennreal_ofReal
    refine (ae_withDensity_iff hd).2 (Filter.Eventually.of_forall fun γ hγ => ?_)
    by_contra ha
    apply hγ
    classical
    have h0 : d.weight E r γ = 0 := by
      rw [StepData.weight, ite_eq_right ha]
    rw [h0, zero_div, ENNReal.ofReal_zero]

end SigmaModel
