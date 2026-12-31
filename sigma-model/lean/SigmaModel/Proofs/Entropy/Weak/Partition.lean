module

public import SigmaModel.Statements.Entropy.Moments
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Tight
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.CouplingLift
public import SigmaModel.Proofs.Bg.Laws.Variation.MaximalCoupling

/-!
# Finite continuity partitions and coupling
P2:L5424, for EntropyWeakTransport.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace SigmaModel.EntropyWeak


private theorem null_frontier_finset_inter {X I : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (s : Finset I) (B : I → Set X)
    (h : ∀ i ∈ s, μ (frontier (B i)) = 0) :
    μ (frontier (⋂ i ∈ s, B i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact null_frontier_inter (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A compact set has a finite cover by small balls of null frontier. -/
theorem exists_null_ball_cover {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ξ : Measure X) [IsFiniteMeasure ξ] {K : Set X}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset X) (a : X → ℝ), (∀ x, 0 < a x ∧ a x < r / 2 ∧
      ξ (frontier (Metric.ball x (a x))) = 0) ∧ K ⊆ ⋃ i ∈ s, Metric.ball i (a i) := by
  classical
  have ex (x : X) : ∃ a : ℝ, 0 < a ∧ a < r / 2 ∧
      ξ (frontier (Metric.ball x a)) = 0 := by
    obtain ⟨a, ha, h⟩ := exists_null_frontier_thickening ξ {x} (show 0 < r / 2 by linarith)
    exact ⟨a, ha.1, ha.2, by simpa only [Metric.thickening_singleton] using h⟩
  choose a ha using ex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x => Metric.ball x (a x))
    (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (ha x).1⟩)
  exact ⟨s, a, ha, hs⟩

/-- The membership labels of a finite family of continuity sets have continuity fibres. -/
theorem finite_continuity_labels {X I : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype I]
    (ξ : Measure X) (B : I → Set X) (hm : ∀ i, MeasurableSet (B i))
    (hn : ∀ i, ξ (frontier (B i)) = 0) :
    ∃ f : X → (I → Bool), Measurable f ∧
      (∀ b, ξ (frontier (f ⁻¹' {b})) = 0) ∧
      ∀ x i, f x i = true ↔ x ∈ B i := by
  classical
  let f : X → I → Bool := fun x i => decide (x ∈ B i)
  have hfibre (b : I → Bool) : f ⁻¹' {b} =
      ⋂ i, if b i then B i else (B i)ᶜ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter]
    constructor
    · intro hx i
      have h := congrFun hx i
      change decide (x ∈ B i) = b i at h
      cases hb : b i <;> simp_all
    · intro hx
      funext i
      have h := hx i
      change decide (x ∈ B i) = b i
      cases hb : b i <;> simp_all
  have hmf (b : I → Bool) : MeasurableSet (f ⁻¹' {b}) := by
    rw [hfibre]
    refine MeasurableSet.iInter fun i => ?_
    split
    · exact hm i
    · exact (hm i).compl
  refine ⟨f, measurable_to_countable (fun x => hmf (f x)), ?_, ?_⟩
  · intro b
    rw [hfibre]
    have h := null_frontier_finset_inter ξ (Finset.univ : Finset I)
      (fun i => if b i then B i else (B i)ᶜ) (fun i _ => by split <;> simp [hn, frontier_compl])
    simpa using h
  · intro x i
    simp [f]

private theorem count_density {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure I) :
    Measure.count.withDensity (fun i => μ {i}) = μ := by
  classical
  apply Measure.ext_of_singleton
  intro i
  rw [count_withDensity, Measure.sum_apply _ (measurableSet_singleton i)]
  simp [Measure.smul_apply, Set.indicator]

/-- A coupling of laws on a finite set with disagreement bounded by the sum of
absolute differences of atom masses. -/
theorem finite_label_coupling {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ ν : Measure I)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (I × I), Bg.IsCoupling μ ν π ∧
      π {z | z.1 ≠ z.2} ≤ ∑ i, ((μ {i} - ν {i}) + (ν {i} - μ {i})) := by
  classical
  let f : Unit × I → ℝ≥0∞ := fun z => μ {z.2}
  let g : Unit × I → ℝ≥0∞ := fun z => ν {z.2}
  have hm (ρ : Measure I) [IsProbabilityMeasure ρ] :
      ∫⁻ i, ρ {i} ∂Measure.count = 1 := by
    have h := congrArg (fun m : Measure I => m univ) (count_density ρ)
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      measure_univ] using h
  obtain ⟨κ, _, hκ⟩ := Bg.MaximalCoupling.proof Unit I Measure.count f g
    Measurable.of_discrete Measurable.of_discrete (fun _ => hm μ) (fun _ => hm ν)
  have h := hκ ()
  refine ⟨κ (), ?_, ?_⟩
  · simpa only [f, g, count_density] using h.1
  · rw [h.2, lintegral_count, tsum_fintype]
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right' (by norm_num)

/-- For two weakly convergent sequences with common limit, one can couple their
terms with arbitrarily small probability of distance at least r. -/
theorem weak_coupling_in_probability {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : ℕ → ProbabilityMeasure X) (ξ : ProbabilityMeasure X)
    (hμ : Tendsto μ atTop (𝓝 ξ)) (hν : Tendsto ν atTop (𝓝 ξ))
    {r : ℝ} (hr : 0 < r) {η : ℝ≥0∞} (hη : 0 < η) (hηfin : η ≠ ∞) :
    ∀ᶠ j in atTop, ∃ π : Measure (X × X), Bg.IsCoupling (μ j) (ν j) π ∧
      π {z | r ≤ dist z.1 z.2} ≤ η := by
  classical
  have hquarter : 0 < η / 4 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨K, hK, hKξ⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := ξ.toMeasure)) (η / 4) hquarter
  obtain ⟨s, a, ha, hs⟩ := exists_null_ball_cover ξ.toMeasure hK hr
  let B : s → Set X := fun i => Metric.ball (i : X) (a i)
  obtain ⟨f, hf, hnull, hmem⟩ := finite_continuity_labels ξ.toMeasure B
    (fun _ => Metric.isOpen_ball.measurableSet) (fun i => (ha i).2.2)
  let b₀ : s → Bool := fun _ => false
  have hb₀ : f ⁻¹' {b₀} ⊆ Kᶜ := by
    intro x hx hxK
    obtain ⟨z, hz, hxz⟩ := by simpa only [mem_iUnion] using hs hxK
    have h := (hmem x ⟨z, hz⟩).2 hxz
    have he : f x = b₀ := hx
    simp [he, b₀] at h
  have hξ₀ : ξ.toMeasure (f ⁻¹' {b₀}) ≤ η / 4 :=
    (measure_mono hb₀).trans (hKξ _ (by simp))
  let m (j : ℕ) := (μ j).toMeasure.map f
  let n (j : ℕ) := (ν j).toMeasure.map f
  have hm (b : s → Bool) : Tendsto (fun j => m j {b}) atTop
      (𝓝 (ξ.toMeasure (f ⁻¹' {b}))) := by
    simpa only [m, Measure.map_apply hf (measurableSet_singleton b)] using
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ (hnull b)
  have hn (b : s → Bool) : Tendsto (fun j => n j {b}) atTop
      (𝓝 (ξ.toMeasure (f ⁻¹' {b}))) := by
    simpa only [n, Measure.map_apply hf (measurableSet_singleton b)] using
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν (hnull b)
  have hsum : Tendsto (fun j => ∑ b, ((m j {b} - n j {b}) + (n j {b} - m j {b})))
      atTop (𝓝 0) := by
    have h (b : s → Bool) : Tendsto
        (fun j => (m j {b} - n j {b}) + (n j {b} - m j {b})) atTop (𝓝 0) := by
      have hfin := measure_ne_top ξ.toMeasure (f ⁻¹' {b})
      simpa using (ENNReal.Tendsto.sub (hm b) (hn b) (Or.inl hfin)).add
        (ENNReal.Tendsto.sub (hn b) (hm b) (Or.inl hfin))
    simpa using tendsto_finsetSum Finset.univ (fun b _ => h b)
  have hhalf : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  have hlt : η / 4 < η / 2 := by
    exact ENNReal.div_lt_div_left hη.ne' hηfin (by norm_num)
  filter_upwards [hsum.eventually_lt_const hhalf, (hm b₀).eventually_lt_const
    (hξ₀.trans_lt hlt)] with j hj hj₀
  let : IsProbabilityMeasure (m j) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (n j) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  obtain ⟨σ, hσ, hσbad⟩ := finite_label_coupling (m j) (n j)
  obtain ⟨π, hπ, hmap⟩ := Bg.CouplingLift.proof X X (s → Bool) (s → Bool)
    (μ j).toMeasure (ν j).toMeasure f f hf hf σ hσ
  refine ⟨π, hπ, ?_⟩
  let A : Set (X × X) := {z | f z.1 ≠ f z.2}
  let C : Set (X × X) := {z | f z.1 = b₀}
  have hA : π A = σ {z | z.1 ≠ z.2} := by
    have hbad : MeasurableSet {z : (s → Bool) × (s → Bool) | z.1 ≠ z.2} :=
      measurableSet_diagonal.compl
    rw [← hmap, Measure.map_apply (hf.prodMap hf) hbad]
    rfl
  have hC : π C = m j {b₀} := by
    change π C = ((μ j).toMeasure.map f) {b₀}
    rw [Measure.map_apply hf (measurableSet_singleton b₀), ← hπ.1,
      Measure.map_apply measurable_fst (hf (measurableSet_singleton b₀))]
    rfl
  have hsub : {z : X × X | r ≤ dist z.1 z.2} ⊆ A ∪ C := by
    intro z hz
    by_contra h
    have he : f z.1 = f z.2 := by
      exact not_not.mp (fun hn => h (Or.inl hn))
    have hb : f z.1 ≠ b₀ := fun hb => h (Or.inr hb)
    obtain ⟨i, hi⟩ : ∃ i, f z.1 i = true := by
      by_contra! h
      apply hb
      funext i
      exact Bool.eq_false_iff.mpr (h i)
    have hx := (hmem z.1 i).1 hi
    have hy := (hmem z.2 i).1 (by rw [← he]; exact hi)
    change dist z.1 (i : X) < a i at hx
    change dist z.2 (i : X) < a i at hy
    have ht := dist_triangle_right z.1 z.2 (i : X)
    change r ≤ dist z.1 z.2 at hz
    exact (not_lt_of_ge hz) (by linarith [(ha i).2.1])
  calc
    _ ≤ π (A ∪ C) := measure_mono hsub
    _ ≤ π A + π C := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := by rw [hA, hC]; exact add_le_add (hσbad.trans hj.le) hj₀.le
    _ = η := ENNReal.add_halves _

end SigmaModel.EntropyWeak


