module

public import SigmaModel.Proofs.Entropy.Product.LogDensity
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Marginal entropy and products of densities

Auxiliary inequality for EntropyConditionalProduct, P2:L5346–5351.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.EntropyProduct

/-- If the product of marginal likelihood ratios has reference mass at most one,
the sum of marginal relative entropies is bounded by joint relative entropy. -/
theorem sum_klDiv_map_le_of_density_mass {I A : Type*} [Fintype I] [MeasurableSpace A]
    {B : I → Type*} [∀ i, MeasurableSpace (B i)]
    (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ∀ i, A → B i) (hf : ∀ i, Measurable (f i))
    (hmass : (∫⁻ x, ∏ i, (P.map (f i)).rnDeriv (Q.map (f i)) (f i x) ∂Q) ≤ 1) :
    (∑ i, klDiv (P.map (f i)) (Q.map (f i))) ≤ klDiv P Q := by
  classical
  by_cases hfin : klDiv P Q = ∞
  · simp [hfin]
  have hpq := klDiv_ne_top_iff.mp hfin
  let P' := fun i => P.map (f i)
  let Q' := fun i => Q.map (f i)
  let (i : I) : IsProbabilityMeasure (P' i) := ⟨by
    change (P.map (f i)) Set.univ = 1
    rw [Measure.map_apply (hf i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let (i : I) : IsProbabilityMeasure (Q' i) := ⟨by
    change (Q.map (f i)) Set.univ = 1
    rw [Measure.map_apply (hf i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfin' (i : I) : klDiv (P' i) (Q' i) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (klDiv_map_le P Q (hf i))
  have hpq' (i : I) := klDiv_ne_top_iff.mp (hfin' i)
  let r := fun i x => (P' i).rnDeriv (Q' i) (f i x)
  let g := fun x => ∏ i, r i x
  have hr (i : I) : Measurable (r i) :=
    (Measure.measurable_rnDeriv _ _).comp (hf i)
  have hg : Measurable g := Finset.measurable_prod _ fun i _ => hr i
  have hpos : ∀ᵐ x ∂P, ∀ i, 0 < r i x := Filter.eventually_all.mpr fun i =>
    (ae_map_iff (hf i).aemeasurable
      (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _))).mp
      (Measure.rnDeriv_pos (hpq' i).1)
  have ht : ∀ᵐ x ∂P, ∀ i, r i x < ∞ := Filter.eventually_all.mpr fun i =>
    (ae_map_iff (hf i).aemeasurable
      (measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const)).mp
      ((hpq' i).1 (Measure.rnDeriv_lt_top (P' i) (Q' i)))
  have hgpos : ∀ᵐ x ∂P, g x ≠ 0 := by
    filter_upwards [hpos] with x hx
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hx i).ne'
  have hlog : (fun x => Real.log (g x).toReal) =ᵐ[P]
      fun x => ∑ i, llr (P' i) (Q' i) (f i x) := by
    filter_upwards [hpos, ht] with x hx hxt
    change Real.log (∏ i, r i x).toReal = _
    rw [ENNReal.toReal_prod, Real.log_prod]
    · rfl
    · exact fun i _ => (ENNReal.toReal_pos (hx i).ne' (hxt i).ne).ne'
  have hi (i : I) : Integrable (fun x => llr (P' i) (Q' i) (f i x)) P :=
    (integrable_map_measure (stronglyMeasurable_llr _ _).aestronglyMeasurable
      (hf i).aemeasurable).mp (hpq' i).2
  have hgint := (integrable_finsetSum Finset.univ (fun i _ => hi i)).congr hlog.symm
  have h := integral_log_density_le_integral_llr P Q hpq.1 hpq.2 g hg hmass hgpos hgint
  rw [integral_congr_ae hlog, integral_finsetSum _ (fun i _ => hi i)] at h
  change (∑ i, klDiv (P' i) (Q' i)) ≤ klDiv P Q
  apply (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr fun i _ => hfin' i) hfin).mp
  rw [ENNReal.toReal_sum (fun i _ => hfin' i), toReal_klDiv_of_measure_eq hpq.1 (by simp)]
  convert h using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toReal_klDiv_of_measure_eq (hpq' i).1 (by simp)]
  exact integral_map (hf i).aemeasurable (stronglyMeasurable_llr _ _).aestronglyMeasurable

end SigmaModel.EntropyProduct
