module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Completeness of total variation

`TotalVariationComplete` constructs the probability limit of the finite restrictions
from the uniform Cauchy bound at L7307.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel.Bg
namespace TotalVariationComplete

private theorem event_limit {X : Type*} [MeasurableSpace X] (μ : ℕ → ProbabilityMeasure X)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i j, N ≤ i → N ≤ j →
      tv (μ i : Measure X) (μ j : Measure X) ≤ ε) (A : Set X) (hA : MeasurableSet A) :
    ∃ l : ℝ≥0∞, Tendsto (fun n => (μ n : Measure X) A) atTop (𝓝 l) := by
  let values (n : ℕ) := (μ n : Measure X).real A
  have hval (n : ℕ) : ENNReal.ofReal (values n) = (μ n : Measure X) A :=
    ofReal_measureReal
  have hcauchy : CauchySeq values := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun i hi j hj => ?_⟩
    have ⟨hij, hji⟩ := TotalVariation.le_iff_event.mp (hN i j hi hj) A hA
    have bound (m n : ℕ) (h : (μ m : Measure X) A ≤
        (μ n : Measure X) A + ENNReal.ofReal (ε / 2)) : values m ≤ values n + ε / 2 := by
      rw [← hval m, ← hval n, ← ENNReal.ofReal_add measureReal_nonneg (half_pos hε).le] at h
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg (half_pos hε).le)).mp h
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [bound j i hji], by linarith [bound i j hij]⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨ENNReal.ofReal l, ?_⟩
  simpa only [Function.comp_def, hval] using
    (ENNReal.continuous_ofReal.tendsto l).comp hl

private theorem limit_event_bound {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) (L : Set X → ℝ≥0∞)
    (hL : ∀ A, MeasurableSet A → Tendsto (fun n => (μ n : Measure X) A) atTop (𝓝 (L A)))
    {ε : ℝ≥0∞} {N : ℕ}
    (hN : ∀ i j, N ≤ i → N ≤ j → tv (μ i : Measure X) (μ j : Measure X) ≤ ε)
    {i : ℕ} (hi : N ≤ i) {A : Set X} (hA : MeasurableSet A) :
    (μ i : Measure X) A ≤ L A + ε ∧ L A ≤ (μ i : Measure X) A + ε := by
  constructor
  · refine ge_of_tendsto ((hL A hA).add tendsto_const_nhds) (eventually_atTop.mpr ⟨N, ?_⟩)
    exact fun j hj => (TotalVariation.le_iff_event.mp (hN i j hi hj) A hA).1
  · refine le_of_tendsto (hL A hA) (eventually_atTop.mpr ⟨N, ?_⟩)
    exact fun j hj => (TotalVariation.le_iff_event.mp (hN i j hi hj) A hA).2

private theorem limit_iUnion {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) (L : Set X → ℝ≥0∞)
    (hL : ∀ A, MeasurableSet A → Tendsto (fun n => (μ n : Measure X) A) atTop (𝓝 (L A)))
    (hclose : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ A, MeasurableSet A →
      (μ N : Measure X) A ≤ L A + ε ∧ L A ≤ (μ N : Measure X) A + ε)
    (A : ℕ → Set X) (hA : ∀ k, MeasurableSet (A k)) (hd : Pairwise (Function.onFun Disjoint A)) :
    L (⋃ k, A k) = ∑' k, L (A k) := by
  classical
  have finite (s : Finset ℕ) : L (⋃ k ∈ s, A k) = ∑ k ∈ s, L (A k) := by
    have hmeas : MeasurableSet (⋃ k ∈ s, A k) :=
      MeasurableSet.biUnion (to_countable _) fun k _ => hA k
    have h := tendsto_finsetSum s (fun k _ => hL (A k) (hA k))
    have e (n : ℕ) : (μ n : Measure X) (⋃ k ∈ s, A k) = ∑ k ∈ s, (μ n : Measure X) (A k) :=
      measure_biUnion_finset (fun _ _ _ _ hij => hd hij) fun k _ => hA k
    exact tendsto_nhds_unique (hL _ hmeas) (by simpa only [← e] using h)
  have hU : MeasurableSet (⋃ k, A k) := MeasurableSet.iUnion hA
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨N, hN⟩ := hclose ((ε : ℝ≥0∞) / 2)
      (ENNReal.half_pos (by exact_mod_cast hε.ne'))
    have hlimit : (μ N : Measure X) (⋃ k, A k) ≤ (∑' k, L (A k)) + ε / 2 := by
      refine le_of_tendsto tendsto_measure_iUnion_accumulate (Eventually.of_forall fun n => ?_)
      have he : accumulate A n = ⋃ k ∈ Finset.range (n + 1), A k := by
        simp [accumulate]
      rw [he]
      have ht : MeasurableSet (⋃ k ∈ Finset.range (n + 1), A k) :=
        MeasurableSet.biUnion (to_countable _) fun k _ => hA k
      exact (hN _ ht).1.trans (add_le_add (by rw [finite]; exact ENNReal.sum_le_tsum _) le_rfl)
    calc
      L (⋃ k, A k) ≤ (μ N : Measure X) (⋃ k, A k) + ε / 2 := (hN _ hU).2
      _ ≤ ((∑' k, L (A k)) + ε / 2) + ε / 2 := add_le_add hlimit le_rfl
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  · refine le_of_tendsto (ENNReal.tendsto_nat_tsum _) (Eventually.of_forall fun n => ?_)
    rw [← finite]
    refine le_of_tendsto_of_tendsto' (hL _ ?_) (hL _ hU) fun j => measure_mono ?_
    · exact MeasurableSet.biUnion (to_countable _) fun k _ => hA k
    · exact iUnion₂_subset fun k _ => subset_iUnion A k

end TotalVariationComplete

open TotalVariationComplete in
theorem TotalVariationComplete.proof : TotalVariationComplete.Stmt := by
  classical
  intro X _ μ hc
  have h : ∀ A : Set X, ∃ l : ℝ≥0∞, MeasurableSet A →
      Tendsto (fun n => (μ n : Measure X) A) atTop (𝓝 l) := by
    intro A
    by_cases hA : MeasurableSet A
    · obtain ⟨l, hl⟩ := event_limit μ hc A hA
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => (hA h).elim⟩
  choose L hL using h
  have h0 : L ∅ = 0 := tendsto_nhds_unique (hL _ MeasurableSet.empty)
    (by simpa only [measure_empty] using tendsto_const_nhds)
  have hadd := limit_iUnion μ L hL fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun _ hA => limit_event_bound μ L hL hN le_rfl hA⟩
  let ν : Measure X := Measure.ofMeasurable (fun A _ => L A) h0 hadd
  have hν A (hA : MeasurableSet A) : ν A = L A := Measure.ofMeasurable_apply A hA
  have hP : IsProbabilityMeasure ν := ⟨by
    rw [hν _ MeasurableSet.univ]
    exact tendsto_nhds_unique (hL _ MeasurableSet.univ)
      (by simpa only [measure_univ] using tendsto_const_nhds)⟩
  refine ⟨⟨ν, hP⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun i hi => TotalVariation.le_iff_event.mpr fun A hA => ?_⟩
  change (μ i : Measure X) A ≤ ν A + ε ∧ ν A ≤ (μ i : Measure X) A + ε
  rw [hν A hA]
  exact limit_event_bound μ L hL hN hi hA

end SigmaModel.Bg
