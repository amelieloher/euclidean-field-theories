module

public import KPZ.Proofs.Sec11.Derivative.Modulus

/-! # Uniform convergence in probability from pointwise pairs and compact moduli -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- Two families tight through distributional convergence in the compact-open topology
are uniformly close on a compact set if they are pointwise close in probability there. -/
public theorem measure_uniform_error_tendsto
    {E : Type*} [PseudoMetricSpace E] [LocallyCompactSpace E] [SigmaCompactSpace E]
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    [MeasurableSpace Ω'] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : ∀ i, Ω i → C(E, ℝ)} {U V : Ω' → C(E, ℝ)}
    (hX : TendstoInDistribution X atTop U μ ν) (hY : TendstoInDistribution Y atTop V μ ν)
    {K : Set E} (hK : IsCompact K)
    (hpoint : ∀ x ∈ K, ∀ e > 0,
      Tendsto (fun n => μ n {ω | e < dist (X n ω x) (Y n ω x)}) atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => μ n {ω | ∃ x ∈ K, e < dist (X n ω x) (Y n ω x)}) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun p hp => (not_lt_of_ge bot_le hp).elim, ?_⟩
  intro p hp
  obtain ⟨q, hq, hqp⟩ := exists_between hp
  let a := q / 2 / 2
  have ha : 0 < a := ENNReal.div_pos_iff.2 ⟨
    (ENNReal.div_pos_iff.2 ⟨hq.ne', by simp⟩).ne', by simp⟩
  have hap : a + a + a < p := by
    refine lt_of_le_of_lt (le_self_add : a + a + a ≤ a + a + a + a) ?_
    rw [add_assoc (a + a), show a + a = q / 2 from ENNReal.add_halves _, ENNReal.add_halves]
    exact hqp
  have he' : 0 < e / 3 := by positivity
  obtain ⟨r, hr, hmodX⟩ := eventually_measure_large_oscillation_lt hX hK he' ha
  obtain ⟨s, hs, hmodY⟩ := eventually_measure_large_oscillation_lt hY hK he' ha
  obtain ⟨N, hNK, hN, hcover⟩ := hK.finite_cover_balls (lt_min hr hs)
  let : Fintype ↥N := hN.fintype
  let B (n : ℕ) (x : ↥N) := {ω | e / 3 < dist (X n ω x) (Y n ω x)}
  have hsum : Tendsto (fun n => ∑ x : ↥N, μ n (B n x)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.univ : Finset ↥N) fun x _ => hpoint x (hNK x.2) (e / 3) he')
  filter_upwards [hmodX, hmodY, hsum.eventually_lt_const ha] with n hnX hnY hnN
  let D₁ := {ω | ∃ x ∈ K, ∃ y ∈ K, dist x y ≤ r ∧ e / 3 ≤ dist (X n ω x) (X n ω y)}
  let D₂ := {ω | ∃ x ∈ K, ∃ y ∈ K, dist x y ≤ s ∧ e / 3 ≤ dist (Y n ω x) (Y n ω y)}
  let D₃ := ⋃ x : ↥N, B n x
  have hnB : μ n D₃ ≤ ∑ x : ↥N, μ n (B n x) := measure_iUnion_fintype_le _ _
  refine (measure_mono (t := (D₁ ∪ D₂) ∪ D₃) ?_).trans_lt
    ((measure_union_le _ _).trans_lt (((add_le_add (measure_union_le _ _) hnB).trans
      (add_le_add (add_le_add hnX.le hnY.le) hnN.le)).trans_lt hap))
  rintro ω ⟨x, hx, hbad⟩
  by_contra hn
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover hx)
  have hzK := hNK hz
  have hxz' := (Metric.mem_ball.mp hxz).le
  have hx₁ : dist (X n ω x) (X n ω z) < e / 3 := lt_of_not_ge
    fun h => hn (Or.inl (Or.inl ⟨x, hx, z, hzK, hxz'.trans (min_le_left _ _), h⟩))
  have hy₁ : dist (Y n ω x) (Y n ω z) < e / 3 := lt_of_not_ge
    fun h => hn (Or.inl (Or.inr ⟨x, hx, z, hzK, hxz'.trans (min_le_right _ _), h⟩))
  have hz₁ : dist (X n ω z) (Y n ω z) ≤ e / 3 := le_of_not_gt
    fun h => hn (Or.inr (mem_iUnion.2 ⟨⟨z, hz⟩, h⟩))
  have htri := (dist_triangle (X n ω x) (X n ω z) (Y n ω x)).trans
    (add_le_add le_rfl (dist_triangle (X n ω z) (Y n ω z) (Y n ω x)))
  rw [dist_comm (Y n ω z) (Y n ω x)] at htri
  linarith only [htri, hx₁, hy₁, hz₁, hbad]

end KPZ.DerivativeProof
