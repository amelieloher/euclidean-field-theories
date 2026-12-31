module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.Regular

/-! Localizing a bound by continuous nonnegative tests, as at paper lines 3085–3088. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set

private theorem covariance_integrable_test_mul {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {f ϑ : X → ℝ}
    (hf : Integrable f μ) (hc : Continuous ϑ) (hn : ∀ x, 0 ≤ ϑ x) (hb : ∀ x, ϑ x ≤ 1) :
    Integrable (fun x => ϑ x * f x) μ := by
  apply hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    change ‖ϑ x * f x‖ ≤ ‖f x‖
    rw [norm_mul, Real.norm_of_nonneg (hn x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

/-- Nonnegative continuous tests supported in an open set detect the sign
of an integrable density almost everywhere in that set. -/
public theorem covariance_ae_nonneg_of_tests {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : Integrable f (μ.restrict U))
    (h : ∀ ϑ : X → ℝ, Continuous ϑ → (∀ x, 0 ≤ ϑ x) → (∀ x, ϑ x ≤ 1) → EqOn ϑ 0 Uᶜ →
      0 ≤ ∫ x in U, ϑ x * f x ∂μ) :
    ∀ᵐ x ∂μ.restrict U, 0 ≤ f x := by
  let ρ := μ.restrict U
  change Integrable f ρ at hf
  let F := hf.aemeasurable.mk f
  have he : f =ᵐ[ρ] F := hf.aemeasurable.ae_eq_mk
  have hF : Integrable F ρ := hf.congr he
  suffices hh : ∀ᵐ x ∂ρ, 0 ≤ F x by
    filter_upwards [hh, he] with x hx hxe
    rwa [hxe]
  have hFm : Measurable F := hf.aemeasurable.measurable_mk
  let W := ρ.withDensity fun x => ENNReal.ofReal |F x|
  let : IsFiniteMeasure W := isFiniteMeasure_withDensity_ofReal hF.norm.hasFiniteIntegral
  let A := U ∩ {x | F x < 0}
  have hA : MeasurableSet A := hU.measurableSet.inter (measurableSet_lt hFm measurable_const)
  by_contra! hbad
  have hρA : ρ A ≠ 0 := by
    intro hz
    apply (not_frequently.mpr ?_) hbad
    have hu : ∀ᵐ x ∂ρ, x ∈ U := ae_restrict_mem hU.measurableSet
    have hz' : ∀ᵐ x ∂ρ, x ∉ A := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [hu, hz'] with x hxu hx
    exact fun hlt => hx ⟨hxu, hlt⟩
  have hWA : 0 < W A := by
    rw [pos_iff_ne_zero, withDensity_apply _ hA]
    intro hz
    have hz' := (lintegral_eq_zero_iff' ((continuous_abs.measurable.comp hFm).ennreal_ofReal.aemeasurable.restrict)).mp hz
    have hy : ∀ᵐ x ∂ρ.restrict A, x ∈ A := ae_restrict_mem hA
    have hz'' : ∀ᵐ x ∂ρ.restrict A, False := by
      filter_upwards [hy, hz'] with x hx heq
      exact (abs_pos.mpr (ne_of_lt hx.2)).not_ge (ENNReal.ofReal_eq_zero.mp heq)
    exact hρA (by simpa only [eventually_false_iff_eq_bot, ae_eq_bot,
      Measure.restrict_eq_zero] using hz'')
  obtain ⟨K, hKA, hK, hWK⟩ := hA.exists_lt_isClosed_of_ne_top
    (μ := W) (measure_ne_top W A) hWA
  obtain ⟨V, hKV, hV, hVsmall⟩ :=
    K.exists_isOpen_lt_of_lt (W K + W K) (ENNReal.lt_add_right (measure_ne_top W K) hWK.ne')
  have hKU : K ⊆ U ∩ V := fun x hx => ⟨(hKA hx).1, hKV hx⟩
  obtain ⟨ϑ, hϑ0, hϑ1, hϑ⟩ :=
    exists_continuous_zero_one_of_isClosed (hU.inter hV).isClosed_compl hK
      (disjoint_compl_left_iff_subset.mpr hKU)
  have hc : Continuous ϑ := ϑ.continuous
  have htest := h ϑ hc (fun x => (hϑ x).1) (fun x => (hϑ x).2)
    (fun x hx => hϑ0 (fun hx' => hx hx'.1))
  have htest' : 0 ≤ ∫ x, ϑ x * F x ∂ρ := by
    refine le_of_le_of_eq htest (integral_congr_ae ?_)
    filter_upwards [he] with x hx using congrArg (ϑ x * ·) hx
  have hI := covariance_integrable_test_mul hF hc (fun x => (hϑ x).1) (fun x => (hϑ x).2)
  have hsplit : ∫ x, ϑ x * F x ∂ρ =
      (∫ x in K, ϑ x * F x ∂ρ) + ∫ x in V \ K, ϑ x * F x ∂ρ := by
    rw [← setIntegral_union disjoint_sdiff_right
      (hV.measurableSet.diff hK.measurableSet) hI.integrableOn hI.integrableOn,
      union_comm K (V \ K), sdiff_union_of_subset hKV]
    symm
    rw [← integral_indicator hV.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ V
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        change 0 = ϑ x * F x
        rw [hϑ0 (fun hx' => hx hx'.2), Pi.zero_apply, zero_mul]
  have hw (S : Set X) (hS : MeasurableSet S) : (W S).toReal = ∫ x in S, |F x| ∂ρ := by
    rw [withDensity_apply _ hS, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => abs_nonneg (F x)) hF.norm.restrict.aestronglyMeasurable]
  have hKneg : ∫ x in K, ϑ x * F x ∂ρ = -(W K).toReal := by
    rw [hw K hK.measurableSet, ← integral_neg]
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    change ϑ x * F x = -|F x|
    rw [hϑ1 hx, Pi.one_apply, one_mul, abs_of_neg (hKA hx).2, neg_neg]
  have hVbound : ∫ x in V \ K, ϑ x * F x ∂ρ ≤ (W (V \ K)).toReal := by
    rw [hw _ (hV.measurableSet.diff hK.measurableSet)]
    apply integral_mono hI.restrict hF.norm.restrict
    intro x
    calc
      _ ≤ ϑ x * |F x| := mul_le_mul_of_nonneg_left (le_abs_self _) (hϑ x).1
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (hϑ x).2
  have hlt : (W (V \ K)).toReal < (W K).toReal := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top W _) (measure_ne_top W _)).mpr
    exact measure_sdiff_lt_of_lt_add hK.measurableSet.nullMeasurableSet hKV
      (measure_ne_top W K) hVsmall
  linarith only [htest', hsplit, hKneg, hVbound, hlt]

end Phi44.Proofs
