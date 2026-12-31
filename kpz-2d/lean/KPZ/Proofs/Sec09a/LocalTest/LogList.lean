module

public import KPZ.Proofs.Sec09a.LocalTest.LogShare
public import KPZ.Proofs.Sec09a.LocalTest.MatchEvents
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sec09a.LocalTest.CovarianceStability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Summing the logarithmic covariance estimate

The assigned parts are disjoint, so the sum of the quadratic errors is bounded
by the second moment of the total mass. Applied first on each exterior list
fibre, this proves the estimate of Step 5 of the proof of Lemma 9.10.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

private theorem lintegral_assigned_sum_le {g : (Plane × Plane) → ℝ≥0∞}
    (T : Finset TestIndex) (μ : Measure (Plane × Plane)) :
    (∑ i ∈ T, ∫⁻ y in assignedEnds T i, g y ∂μ) ≤ ∫⁻ y, g y ∂μ := by
  rw [← lintegral_biUnion_finset (assignedEnds_disjoint T) (fun i _ => measurableSet_assignedEnds T i)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private theorem matchWeight_real_sum (T : Finset TestIndex) (μ : Measure (Plane × Plane))
    [IsFiniteMeasure μ] :
    (∑ i ∈ T, μ.real (assignedEnds T i)) = μ.real (matchingEnds T) := by
  rw [show (∑ i ∈ T, μ.real (assignedEnds T i)) =
      (∑ i ∈ T, μ (assignedEnds T i)).toReal from
    (ENNReal.toReal_sum (fun i _ => (measure_lt_top μ (assignedEnds T i)).ne)).symm,
    sum_measure_assignedEnds, Measure.real]

private theorem integral_of_fibres_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Countable ι] (K : Ω → ι) (D : ∀ i, MeasurableSet {ω | K ω = i})
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ i, (∫ ω in {ω | K ω = i}, f ω ∂P) ≤ ∫ ω in {ω | K ω = i}, g ω ∂P) :
    (∫ ω, f ω ∂P) ≤ ∫ ω, g ω ∂P := by
  let A (i : ι) := {ω | K ω = i}
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := fun _ _ hij =>
    disjoint_left.2 fun _ hi hj => hij (hi.symm.trans hj)
  have he : (⋃ i, A i) = univ := eq_univ_of_forall fun ω => mem_iUnion.2 ⟨K ω, rfl⟩
  have hs₁ := hasSum_integral_iUnion D hdis (hf.integrableOn (s := ⋃ i, A i))
  have hs₂ := hasSum_integral_iUnion D hdis (hg.integrableOn (s := ⋃ i, A i))
  rw [he, Measure.restrict_univ] at hs₁ hs₂
  rw [← hs₁.tsum_eq, ← hs₂.tsum_eq]
  exact Summable.tsum_le_tsum h hs₁.summable hs₂.summable

/-- The sum of the conditional logarithmic covariance bounds, integrated over
the exterior list. -/
public theorem logList_lower (hAssoc : Association.partCond.Stmt)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {H : {m : MeasurableSpace Ω // m ≤ mΩ}} (κ : Kernel[H.1] Ω (Plane × Plane))
    [IsMarkovKernel κ] (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (t : ℝ)
    (hind : Indep H.1 (noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)) P)
    (f : TestIndex → Ω → ℝ)
    (hf : ∀ i, Measurable[noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ)] (f i))
    (hfm : ∀ i, IsCondNondecreasingInNoise ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ univ) H P (f i))
    {B a : ℝ} (hB : 0 ≤ B) (hfB : ∀ i ω, 0 ≤ f i ω ∧ f i ω ≤ B) (ha : 0 ≤ a)
    (hfixed : ∀ i, ∀ y ∈ matchEnds i,
      a ≤ (∫ ω, f i ω * (middleBridgeMass η d v ξ t y.1 y.2 ω).toReal ∂P) - ∫ ω, f i ω ∂P)
    {Z : Ω → ℝ≥0∞} (hZ : Z =ᵐ[P] bridgeShare (ξ := ξ) η d v t κ)
    (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0 ∧ Z ω ≠ ⊤)
    (hZ₂ : MemLp (fun ω => (Z ω).toReal) 2 P)
    (hlog : Integrable (fun ω => Real.log (Z ω).toReal) P)
    (K : Ω → Finset TestIndex) (hK : ∀ T, MeasurableSet[H.1] {ω | K ω = T})
    {X : Ω → ℝ} (hX : ∀ ω, X ω = ∑ i ∈ K ω, (f i ω - (∫ ω', f i ω' ∂P)))
    (hXlog : Integrable (fun ω => X ω * Real.log (Z ω).toReal) P)
    {Q : ℝ} (hQ : 0 < Q) :
    a * (∫ ω, (κ ω).real (matchingEnds (K ω)) ∂P) / Q -
      B * (∫ ω, (Z ω).toReal ^ 2 ∂P) / Q ^ 2 ≤
        ∫ ω, X ω * Real.log (Z ω).toReal ∂P := by
  let z (ω : Ω) := (Z ω).toReal
  let L (ω : Ω) := Real.log (z ω)
  let m (i : TestIndex) := ∫ ω', f i ω' ∂P
  let g (i : TestIndex) (ω : Ω) := f i ω - m i
  let p (ω : Ω) := (κ ω).real (matchingEnds (K ω))
  let N := noiseSigma ξ (Icc (t + 1 / 4) (t + 3 / 4) ×ˢ (univ : Set Plane))
  let : MeasurableSpace Ω := mΩ
  have hN : N ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hF (i : TestIndex) : Measurable (f i) := (hf i).mono hN le_rfl
  have hp : Integrable p P := by
    have hm : Measurable p :=
      ((measurable_matchWeight κ K hK).mono H.2 le_rfl).ennreal_toReal
    refine integrable_of_mem_Icc (B := 1) hm.aestronglyMeasurable fun ω => ⟨ENNReal.toReal_nonneg, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans_eq
      (measure_univ (μ := κ ω)))).trans_eq ENNReal.toReal_one
  have hg (i : TestIndex) : AEStronglyMeasurable (g i) P := ((hF i).sub_const _).aestronglyMeasurable
  have hgB (i : TestIndex) : ∀ᵐ ω ∂P, ‖g i ω‖ ≤ B + |m i| :=
    Eventually.of_forall fun ω => (norm_sub_le _ _).trans (by
      rw [Real.norm_of_nonneg (hfB i ω).1, Real.norm_eq_abs]
      exact add_le_add_left (hfB i ω).2 _)
  have hG (i : TestIndex) : Integrable (fun ω => g i ω * L ω) P :=
    hlog.bdd_mul (hg i) (hgB i)
  have hc : Integrable (fun ω => a / Q * p ω - B / Q ^ 2 * z ω ^ 2) P :=
    (hp.const_mul _).sub (hZ₂.integrable_sq.const_mul _)
  have hL : Integrable (fun ω => X ω * L ω) P := hXlog
  suffices hh : (∫ ω, a / Q * p ω - B / Q ^ 2 * z ω ^ 2 ∂P) ≤ ∫ ω, X ω * L ω ∂P by
    rw [integral_sub (hp.const_mul _) (hZ₂.integrable_sq.const_mul _), integral_const_mul,
      integral_const_mul] at hh
    convert hh using 1
    ring
  apply integral_of_fibres_le K (fun T => H.2 _ (hK T)) hc hL
  intro T
  let D := {ω | K ω = T}
  have hD : MeasurableSet[H.1] D := hK T
  let S := assignedEnds T
  let hS (i : TestIndex) := measurableSet_assignedEnds T i
  let U (i : TestIndex) := bridgeShare (ξ := ξ) η d v t (κ.restrict (hS i))
  let pᵢ (i : TestIndex) (ω : Ω) := (κ ω).real (S i)
  let J (i : TestIndex) (ω : Ω) := z ω * (U i ω).toReal
  have hJ (i : TestIndex) : Integrable (J i) P := by
    obtain ⟨F, hF', hFa⟩ := exists_frozenBridgeMixture hξ (κ.restrict (hS i)) η hd hv hdl t
    have hId : @Measurable Ω Ω mΩ H.1 id := measurable_id.mono H.2 le_rfl
    have hFp : Measurable (fun ω => F (ω, ω)) :=
      hF'.comp ((measurable_id.mono H.2 le_rfl).prodMk (measurable_id.mono hN le_rfl))
    have hUi : AEStronglyMeasurable (fun ω => (U i ω).toReal) P :=
      hFp.ennreal_toReal.aestronglyMeasurable.congr
        ((hFa id hId).mono fun _ h => congrArg ENNReal.toReal h)
    refine hZ₂.integrable_sq.mono' (hZ₂.aestronglyMeasurable.mul hUi) ?_
    filter_upwards [hZ, hZpos] with ω hw hfω
    have hUle : U i ω ≤ Z ω := by
      rw [hw]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    have hh := ENNReal.toReal_mono hfω.2 hUle
    change ‖z ω * (U i ω).toReal‖ ≤ z ω ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), pow_two]
    exact mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg
  have hpi (i : TestIndex) : Integrable (pᵢ i) P := by
    have hm : Measurable (pᵢ i) :=
      ((κ.measurable_coe (hS i)).mono H.2 le_rfl).ennreal_toReal
    refine integrable_of_mem_Icc (B := 1) hm.aestronglyMeasurable fun ω => ⟨ENNReal.toReal_nonneg, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans_eq
      (measure_univ (μ := κ ω)))).trans_eq ENNReal.toReal_one
  have hbound i : (a * (∫ ω in D, pᵢ i ω ∂P)) / Q -
      B * (∫ ω in D, J i ω ∂P) / Q ^ 2 ≤ ∫ ω in D, g i ω * L ω ∂P :=
    assigned_log_transfer hAssoc hξ κ η hd hv hdl t hind (hS i) (hf i) (hfm i) (hfB i) ha
      (fun y hy => hfixed i y (assignedEnds_subset T i hy)) hZ hZpos hZ₂ hlog hQ hD
  have hpE : (∑ i ∈ T, ∫ ω in D, pᵢ i ω ∂P) = ∫ ω in D, p ω ∂P := by
    rw [← integral_finsetSum _ (fun i _ => (hpi i).restrict)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (H.2 _ hD)] with ω hω
    change K ω = T at hω
    change (∑ i ∈ T, (κ ω).real (S i)) = (κ ω).real (matchingEnds (K ω))
    rw [hω]
    exact matchWeight_real_sum T (κ ω)
  have hJE : (∑ i ∈ T, ∫ ω in D, J i ω ∂P) ≤ ∫ ω in D, z ω ^ 2 ∂P := by
    rw [← integral_finsetSum _ (fun i _ => (hJ i).restrict)]
    refine integral_mono_ae (integrable_finsetSum _ (fun i _ => (hJ i).restrict)) hZ₂.integrable_sq.restrict ?_
    apply ae_restrict_of_ae
    filter_upwards [hZ, hZpos] with ω hw hfω
    have hUle : (∑ i ∈ T, U i ω) ≤ Z ω := by
      rw [hw]
      exact lintegral_assigned_sum_le T (κ ω)
    have hUfin (i : TestIndex) (hi : i ∈ T) : U i ω ≠ ⊤ :=
      ((Finset.single_le_sum (f := fun i => U i ω) (fun _ _ => zero_le) hi).trans hUle).trans_lt
        hfω.2.lt_top |>.ne
    have hRU := ENNReal.toReal_mono hfω.2 hUle
    rw [ENNReal.toReal_sum hUfin] at hRU
    change (∑ i ∈ T, z ω * (U i ω).toReal) ≤ z ω ^ 2
    rw [← Finset.mul_sum, pow_two]
    exact mul_le_mul_of_nonneg_left hRU ENNReal.toReal_nonneg
  have hGE : (∑ i ∈ T, ∫ ω in D, g i ω * L ω ∂P) = ∫ ω in D, X ω * L ω ∂P := by
    rw [← integral_finsetSum _ (fun i _ => (hG i).restrict)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (H.2 _ hD)] with ω hω
    change K ω = T at hω
    simp only [← Finset.sum_mul, hX, hω, g, m]
  have hsum := Finset.sum_le_sum (s := T) (fun i _ => hbound i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Finset.sum_div, ← Finset.mul_sum, hpE, hGE] at hsum
  change (∫ ω in D, a / Q * p ω - B / Q ^ 2 * z ω ^ 2 ∂P) ≤ ∫ ω in D, X ω * L ω ∂P
  rw [integral_sub (hp.const_mul _).restrict (hZ₂.integrable_sq.const_mul _).restrict,
    integral_const_mul, integral_const_mul]
  have herr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJE hB) (sq_nonneg Q)
  linarith only [hsum, herr,
    (show a / Q * (∫ ω in D, p ω ∂P) = a * (∫ ω in D, p ω ∂P) / Q by ring),
    (show B / Q ^ 2 * (∫ ω in D, z ω ^ 2 ∂P) = B * (∫ ω in D, z ω ^ 2 ∂P) / Q ^ 2 by ring)]

end KPZ.LocalTest
