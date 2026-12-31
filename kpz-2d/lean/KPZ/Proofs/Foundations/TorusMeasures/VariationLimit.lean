module

public import KPZ.Statements.Foundations.SignedMeasureLimit
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Completeness of finite signed measures for the variation used in
Steps 3 and 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology Function

namespace KPZ.Foundations

private theorem signedVariation_disjoint_sum {α : Type} [MeasurableSpace α]
    (v : SignedMeasure α) (S : ℕ → Set α) (hm : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on S)) (k : ℕ) :
    ∑ i ∈ Finset.range k, ‖v (S i)‖ ≤ v.totalVariation.real univ := by
  calc
    _ ≤ ∑ i ∈ Finset.range k, v.totalVariation.real (S i) :=
      Finset.sum_le_sum fun i _ => v.norm_le_totalVariation (S i)
    _ = v.totalVariation.real (⋃ i ∈ Finset.range k, S i) :=
      (measureReal_biUnion_finset (fun _ _ _ _ hij => hd hij) (fun i _ => hm i)).symm
    _ ≤ _ := measureReal_mono (subset_univ _)

private theorem signedVariation_hasSum_of_uniform_limit {α : Type} [MeasurableSpace α]
    (ν : ℕ → SignedMeasure α) (u : Set α → ℝ)
    (hu : ∀ S, Tendsto (fun p => ν p S) atTop (𝓝 (u S)))
    (hb : ∀ ε > (0 : ℝ), ∃ N, ∀ p ≥ N, ∀ S, ‖ν p S - u S‖ ≤ ε)
    (hM : ∃ M : ℝ, ∀ᶠ p in atTop, (ν p).totalVariation.real univ ≤ M)
    (S : ℕ → Set α) (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S)) :
    HasSum (fun i => u (S i)) (u (⋃ i, S i)) := by
  classical
  obtain ⟨M, hM⟩ := hM
  have hs : Summable (fun i => ‖u (S i)‖) := by
    refine summable_of_sum_range_le (c := M) (fun _ => norm_nonneg _) fun k => ?_
    have ht : Tendsto (fun p => ∑ i ∈ Finset.range k, ‖ν p (S i)‖) atTop
        (𝓝 (∑ i ∈ Finset.range k, ‖u (S i)‖)) :=
      tendsto_finsetSum _ fun i _ => (hu (S i)).norm
    exact le_of_tendsto ht (hM.mono fun p hp => (signedVariation_disjoint_sum (ν p) S hm hd k).trans hp)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).2
  have he (k : ℕ) : u (⋃ i ∈ Finset.range k, S i) = ∑ i ∈ Finset.range k, u (S i) := by
    have ht := hu (⋃ i ∈ Finset.range k, S i)
    simp_rw [VectorMeasure.of_biUnion_finset (fun _ _ _ _ hij => hd hij) (fun i _ => hm i)] at ht
    exact tendsto_nhds_unique ht (tendsto_finsetSum _ fun i _ => hu (S i))
  simp_rw [← he]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp⟩ := hb (ε / 3) (by positivity)
  have ht := Metric.tendsto_atTop.mp ((ν p).m_iUnion hm hd).tendsto_sum_nat (ε / 3) (by positivity)
  obtain ⟨K, hK⟩ := ht
  refine ⟨K, fun k hk => ?_⟩
  have hmid : dist (ν p (⋃ i ∈ Finset.range k, S i)) (ν p (⋃ i, S i)) < ε / 3 := by
    rw [VectorMeasure.of_biUnion_finset (fun _ _ _ _ hij => hd hij) (fun i _ => hm i)]
    exact hK k hk
  have hleft : dist (u (⋃ i ∈ Finset.range k, S i)) (ν p (⋃ i ∈ Finset.range k, S i)) ≤ ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact hp p le_rfl _
  have hright : dist (ν p (⋃ i, S i)) (u (⋃ i, S i)) ≤ ε / 3 := by
    rw [dist_eq_norm]
    exact hp p le_rfl _
  have h := dist_triangle4 (u (⋃ i ∈ Finset.range k, S i)) (ν p (⋃ i ∈ Finset.range k, S i))
    (ν p (⋃ i, S i)) (u (⋃ i, S i))
  linarith only [h, hleft, hmid, hright]

private theorem signedVariation_univ_le {α : Type} [MeasurableSpace α]
    (v : SignedMeasure α) {ε : ℝ} (h : ∀ S, ‖v S‖ ≤ ε) :
    v.totalVariation univ ≤ ENNReal.ofReal (ε + ε) := by
  obtain ⟨S, hS, hpos, hneg, hp, hn⟩ := v.toJordanDecomposition_spec
  have hreal : v.totalVariation.real univ = v S - v Sᶜ := by
    rw [SignedMeasure.totalVariation, measureReal_add_apply, hp, hn,
      SignedMeasure.toMeasureOfZeroLE_real_apply _ hpos hS MeasurableSet.univ,
      SignedMeasure.toMeasureOfLEZero_real_apply _ hneg hS.compl MeasurableSet.univ]
    simp only [inter_univ, sub_eq_add_neg]
  have hle : v.totalVariation.real univ ≤ ε + ε := by
    rw [hreal, sub_eq_add_neg]
    exact add_le_add ((le_abs_self _).trans (h S)) ((neg_le_abs _).trans (h Sᶜ))
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal hle

public theorem signedMeasureVariationLimit : SignedMeasureVariationLimit.Stmt := by
  intro α _ ν h
  have hd (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ p q, N ≤ p → N ≤ q →
      ∀ S, ‖ν p S - ν q S‖ ≤ ε := by
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun p q hp hq S => ?_⟩
    change ‖(ν p - ν q) S‖ ≤ ε
    refine ((ν p - ν q).norm_le_totalVariation S).trans ?_
    rw [measureReal_def, ← ENNReal.toReal_ofReal hε.le]
    exact ENNReal.toReal_mono (by simp) ((measure_mono (subset_univ _)).trans (hN p q hp hq))
  have hc (S : Set α) : CauchySeq (fun p => ν p S) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := hd (ε / 2) (by positivity)
    exact ⟨N, fun p hp q hq => (dist_eq_norm _ _).trans_lt ((hN p q hp hq S).trans_lt (half_lt_self hε))⟩
  choose u hu using fun S => cauchySeq_tendsto_of_complete (hc S)
  have hb (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ p ≥ N, ∀ S, ‖ν p S - u S‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hd ε hε
    exact ⟨N, fun p hp S => le_of_tendsto ((tendsto_const_nhds.sub (hu S)).norm)
      ((eventually_ge_atTop N).mono fun q hq => hN p q hp hq S)⟩
  have hM : ∃ M : ℝ, ∀ᶠ p in atTop, (ν p).totalVariation.real univ ≤ M := by
    obtain ⟨N, hN⟩ := h 1 zero_lt_one
    refine ⟨1 + (ν N).totalVariation.real univ, (eventually_ge_atTop N).mono fun p hp => ?_⟩
    have hh := VectorMeasure.variation_add_le (μ := ν p - ν N) (ν := ν N) univ
    rw [sub_add_cancel, ← SignedMeasure.totalVariation_eq_variation, Measure.add_apply,
      ← SignedMeasure.totalVariation_eq_variation, ← SignedMeasure.totalVariation_eq_variation] at hh
    have hle := hh.trans (add_le_add_left (hN p N hp le_rfl) _)
    simp only [measureReal_def]
    rw [← ENNReal.toReal_ofReal zero_le_one,
      ← ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by simp) hle
  let v : SignedMeasure α := {
    measureOf' := u
    empty' := tendsto_nhds_unique (hu ∅) (by simpa only [VectorMeasure.empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    not_measurable' := fun S hS => tendsto_nhds_unique (hu S) (by
      simpa only [VectorMeasure.not_measurable _ hS] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    m_iUnion' := fun S hm hdis => signedVariation_hasSum_of_uniform_limit ν u hu hb hM S hm hdis }
  refine ⟨v, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  let δ := (min ε 1).toReal / 2
  have hδ : 0 < δ := by
    exact half_pos (ENNReal.toReal_pos (ne_of_gt (lt_min hε zero_lt_one)) (by simp))
  obtain ⟨N, hN⟩ := hb δ hδ
  filter_upwards [eventually_ge_atTop N] with p hp
  refine (signedVariation_univ_le (ν p - v) (hN p hp)).trans ?_
  have he : δ + δ = (min ε 1).toReal := by dsimp [δ]; ring
  rw [he, ENNReal.ofReal_toReal (by simp)]
  exact min_le_left _ _

end KPZ.Foundations
