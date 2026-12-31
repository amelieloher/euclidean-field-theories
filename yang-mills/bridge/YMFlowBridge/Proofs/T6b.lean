import YMFlowBridge.Statements.Average

/-!
# Proof of T6b

The native prediction preimage is a disjoint union of measurable tag fibres.
-/

namespace Bridge.T6b

open MeasureTheory Set YMFlow YM.RG

private theorem measurableSet_quantile_fibre {X ι : Type} [MeasurableSpace X]
    [Fintype ι] [Nonempty ι] (m : ι → ℝ) {u : X → ℝ} (hu : Measurable u) (i : ι) :
    MeasurableSet {x | quantile m (u x) = i} := by
  classical
  let indices (x : X) :=
    Finset.univ.filter fun j : Fin (Fintype.card ι) => u x < partialMass m (j + 1)
  let select (s : Finset (Fin (Fintype.card ι))) : ι :=
    if hs : s.Nonempty then (Fintype.equivFin ι).symm (s.min' hs)
    else Classical.arbitrary ι
  have hindices : Measurable indices := by
    refine measurable_finset_iff.mpr fun j => measurableSet_setOf.mp ?_
    simpa only [indices, Finset.mem_filter, Finset.mem_univ, true_and] using
      measurableSet_lt hu (measurable_const (a := partialMass m (j + 1)))
  have heq (x : X) : quantile m (u x) = select (indices x) := by
    unfold quantile select
    split
    · rename_i h
      have hn : (indices x).Nonempty := by
        obtain ⟨j, hj⟩ := h
        exact ⟨j, by simp [indices, hj]⟩
      rw [dif_pos hn]
    · rename_i h
      have hn : ¬ (indices x).Nonempty := by
        rintro ⟨j, hj⟩
        exact h ⟨j, (Finset.mem_filter.mp hj).2⟩
      rw [dif_neg hn]
  simp only [heq]
  exact hindices (Set.to_countable {s | select s = i}).measurableSet

private theorem measurableSet_choices_fibre {Gg : YM.Gauge} {c f : ℕ+}
    (S : StepData c f) (U : YM.Wilson.Config Gg f) (k : S.Choices) :
    MeasurableSet {ω : Ω c | choicesOf S U ω = k} := by
  let sites (ω : Ω c) : S.SitesChoice := fun y =>
    quantile (S.patch.frameMass S.kernel (YM.Lattice.expandAt (S.ratio.embed y) U))
      (ω (Sum.inl y) : ℝ)
  let bonds (ω : Ω c) : S.BondChoice := fun e =>
    quantile (S.patch.predictorMass S.kernel (S.connector U k.1 e)) (ω (Sum.inr e) : ℝ)
  have heq : {ω : Ω c | choicesOf S U ω = k} =
      (⋂ y, {ω | sites ω y = k.1 y}) ∩ (⋂ e, {ω | bonds ω e = k.2 e}) := by
    ext ω
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    change (sites ω, _) = k ↔ _
    constructor
    · intro hk
      have hs : sites ω = k.1 := congrArg Prod.fst hk
      constructor
      · exact fun y => congrFun hs y
      · intro e
        have hb := congrFun (congrArg Prod.snd hk) e
        change quantile (S.patch.predictorMass S.kernel (S.connector U (sites ω) e))
          (ω (Sum.inr e) : ℝ) = k.2 e at hb
        rwa [hs] at hb
    · rintro ⟨hs, hb⟩
      have hsites : sites ω = k.1 := funext hs
      refine Prod.ext hsites (funext fun e => ?_)
      change quantile (S.patch.predictorMass S.kernel (S.connector U (sites ω) e))
        (ω (Sum.inr e) : ℝ) = k.2 e
      rw [hsites]
      exact hb e
  rw [heq]
  exact (MeasurableSet.iInter fun y =>
    measurableSet_quantile_fibre _ (continuous_subtype_val.measurable.comp
      (measurable_pi_apply (Sum.inl y))) _).inter (MeasurableSet.iInter fun e =>
    measurableSet_quantile_fibre _ (continuous_subtype_val.measurable.comp
      (measurable_pi_apply (Sum.inr e))) _)

private theorem map_eq_sum_dirac {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] (μ : Measure X) (tags : X → ι) (predict : ι → Y)
    (hf : ∀ i, MeasurableSet {x | tags x = i}) :
    μ.map (predict ∘ tags) = ∑ i, μ {x | tags x = i} • Measure.dirac (predict i) := by
  classical
  have hpre (s : Set Y) :
      (predict ∘ tags) ⁻¹' s = ⋃ i ∈ Finset.univ.filter (fun i => predict i ∈ s),
        {x | tags x = i} := by
    ext x
    simp only [mem_preimage, Function.comp_apply, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_setOf_eq]
    exact ⟨fun hx => ⟨tags x, hx, rfl⟩, fun ⟨i, hi, hx⟩ => hx.symm ▸ hi⟩
  have hm : Measurable (predict ∘ tags) := by
    intro s _
    rw [hpre]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ => hf i
  ext s hs
  rw [Measure.map_apply hm hs, hpre, measure_biUnion_finset, Measure.finsetSum_apply,
    Finset.sum_filter]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : predict i ∈ s <;>
      simp [hi, Measure.smul_apply, Measure.dirac_apply' _ hs, Set.indicator]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  · exact fun i _ => hf i

theorem proof (n : ℕ) (hlaw : ChoiceLaw.Stmt) : T6b.Stmt n := by
  classical
  intro p b hb3 ho Lc Lf h U
  let S := stepData p.kernel b hb3 ho h
  change (omegaLaw Lc).map (S.prediction (read U) ∘ choicesOf S (read U)) =
    ∑ k : S.Choices, ENNReal.ofReal (S.likelihood (read U) k) •
      Measure.dirac (S.prediction (read U) k)
  rw [map_eq_sum_dirac _ _ _ (measurableSet_choices_fibre S (read U))]
  simp only [hlaw S (p.has S.patch) (read U)]

end Bridge.T6b
