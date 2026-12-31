module

public import Phi44.Proofs.P1.OU.CriticalObservationInputs
public import Phi44.Proofs.P1.OU.LinearCompactMoment
public import Phi44.Proofs.P1.OU.LowFrequencyApproximation
import Phi44.Proofs.P1.OU.ObservationReplacement

/-!
# Removing the lower Fourier cutoff in the observation limit

The small-frequency residual has bounded spatial L¹ norm and vanishing
supremum. Choosing the near/far radius inversely with the removed
frequency scale makes the lattice and continuum Green bounds vanish.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped NNReal

namespace Phi44.Proofs

/-- After removal of the small-frequency residual, both the critical
and linear first-moment errors have order at most the cutoff radius. -/
public theorem ou_low_frequency_observation_errors
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (φ : ℝ → Ω → Field) {B : ℝ} (hB : 0 ≤ B) (hTest : OUCriticalTestBound φ P B)
    {ξ' : (ℝ × Space → ℝ) → Ω' → ℝ} {Φ : ℝ → Ω' → RealDistribution} {η ν : ℝ}
    (hΦ : IsLinearSolution η ν ξ' Φ P') (hCov : FreeFieldCovarianceIntegrable.Stmt)
    (f : SchwartzTestFn) {F : ℝ} (hs : ∀ q, ouAngularFourier f q ≠ 0 → euclidNorm q ≤ F) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ (s : ℝ≥0),
        (∀ R > (0 : ℝ), Integrable (rescaledTested φ R (ouLowFrequencyResidual r f) s) P ∧
          (∫ w, |rescaledTested φ R (ouLowFrequencyResidual r f) s w| ∂P) ≤ C * r) ∧
        Integrable (fun w => Φ s w (ouLowFrequencyResidual r f)) P' ∧
          (∫ w, |Φ s w (ouLowFrequencyResidual r f)| ∂P') ≤ C * r := by
  obtain ⟨M, hM, hApprox⟩ := ou_low_frequency_residual_bounds f
  let L := M ^ 2 * (ouTestGreenUnit + 1)
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) (add_nonneg ou_testGreenUnit_nonneg zero_le_one)
  let N := ν⁻¹ * (4 * Real.pi ^ 2)⁻¹
  have hN : 0 ≤ N := by dsimp [N]; positivity [hΦ.stiffness_pos]
  let C := Real.sqrt (B * L) + Real.sqrt (N * L)
  have hC : 0 ≤ C := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hApprox, self_mem_nhdsWithin] with r hr hpos s
  have hr₀ : 0 < r := hpos
  let g := ouLowFrequencyResidual r f
  let A := M * r ^ 4
  have hA : 0 ≤ A := mul_nonneg hM (pow_nonneg hr₀.le _)
  have hSup : ∀ᵐ y ∂volume, |g y| ≤ A := Eventually.of_forall hr.2
  have hg (q : Fin 4 → ℝ) (hq : ouAngularFourier g q ≠ 0) : euclidNorm q ≤ F :=
    ou_low_frequency_residual_support f r hs q hq
  have hE : ouGreenTestBound A (∫ y, |g y|) r⁻¹ ≤ L * r ^ 2 := by
    refine (ou_green_test_bound_mono (d := r⁻¹) hA (integral_nonneg fun _ => abs_nonneg _) hr.1).2.trans_eq ?_
    unfold ouGreenTestBound A L
    field_simp [hr₀.ne']
  have hsqrt {V : ℝ} (hV : 0 ≤ V) :
      Real.sqrt (V * ouGreenTestBound A (∫ y, |g y|) r⁻¹) ≤ Real.sqrt (V * L) * r := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE hV)).trans_eq ?_
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hV hL), Real.sqrt_sq hr₀.le]
  constructor
  · intro R hR
    have hh := hTest s R hR g A hA hSup r⁻¹ (inv_pos.mpr hr₀)
    exact ⟨hh.2.1, hh.2.2.trans ((hsqrt hB).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hr₀.le))⟩
  · have hh := ou_linear_compact_mean_le hΦ hCov (NNReal.coe_nonneg s) g hg
    have hh' := ou_free_field_covariance_bound hCov hΦ.stiffness_pos g (inv_pos.mpr hr₀) hSup
    exact ⟨hh.1, hh.2.trans ((Real.sqrt_le_sqrt hh').trans ((hsqrt hN).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hr₀.le)))⟩

/-- Annular characteristic convergence extends to compact-frequency
tests, including tests with nonzero Fourier transform at zero. -/
public theorem ou_compact_observation_limit
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (φ : ℝ → Ω → Field) {B : ℝ} (hB : 0 ≤ B) (hTest : OUCriticalTestBound φ P B)
    (hmφ : ∀ s, 0 ≤ s → AEMeasurable (φ s) P)
    {ξ' : (ℝ × Space → ℝ) → Ω' → ℝ} {Φ : ℝ → Ω' → RealDistribution} {η ν : ℝ}
    (hΦ : IsLinearSolution η ν ξ' Φ P') (hCov : FreeFieldCovarianceIntegrable.Stmt)
    (hmΦ : ∀ (s : ℝ≥0) (f : SchwartzTestFn), AEStronglyMeasurable (fun w => Φ s w f) P')
    (K : ℕ) (t : ℕ → ℝ≥0)
    (hAnn : ∀ a > (0 : ℝ), ∀ f : ℕ → SchwartzTestFn,
      (∀ j q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹) →
      Tendsto (ouCriticalObservationChar φ P K t f) atTop (𝓝 (ouLinearObservationChar Φ P' K t f)))
    (f : ℕ → SchwartzTestFn) {F : ℝ}
    (hs : ∀ j q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ F) :
    Tendsto (ouCriticalObservationChar φ P K t f) atTop (𝓝 (ouLinearObservationChar Φ P' K t f)) := by
  apply ou_tendsto_char_of_approx
  intro ε hε
  choose C hC hE using fun j => ou_low_frequency_observation_errors P P' φ hB hTest hΦ hCov (f j) (hs j)
  let c := ∑ j ∈ range K, C j
  have hc : 0 ≤ c := sum_nonneg fun j _ => hC j
  obtain ⟨r, hr, hErr⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (show 0 < ε / (c + 1) by positivity))
    ((eventually_all_finset (range K)).mpr fun j _ => hE j)).exists
  have hr₀ : 0 < r := hr.1
  let g := fun j => f j - ouLowFrequencyResidual r (f j)
  let a := min (2 * Real.pi * r) ((max 1 F)⁻¹)
  have hA : 0 < a := lt_min (by positivity) (inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)))
  have haF : F ≤ a⁻¹ := (le_max_right _ _).trans (by
    have h := inv_anti₀ hA (min_le_right (2 * Real.pi * r) ((max 1 F)⁻¹))
    rwa [inv_inv] at h)
  have hG (j : ℕ) (q : Fin 4 → ℝ) (hq : ouAngularFourier (g j) q ≠ 0) : euclidNorm q ∈ Icc a a⁻¹ := by
    have h := ou_remove_low_frequency_annular (f j) hr₀ (hs j) q hq
    exact ⟨(min_le_left _ _).trans h.1, h.2.trans haF⟩
  have he (j : ℕ) : f j - g j = ouLowFrequencyResidual r (f j) := sub_sub_cancel _ _
  have hSmall : (∑ j ∈ range K, C j * r) < ε := by
    rw [← sum_mul]
    have h := (lt_div_iff₀ (by positivity : 0 < c + 1)).mp hr.2
    nlinarith only [h, hr₀.le]
  refine ⟨ouCriticalObservationChar φ P K t g, ouLinearObservationChar Φ P' K t g, hAnn a hA g hG, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    refine (ou_critical_char_replacement φ K t f g R
      (fun j _ => hmφ _ (by positivity))
      (fun j _ h => ou_critical_test_bound_integrable φ P hTest (t (j + 1)) hR h)
      (fun j => C j * r) (fun j hj => ?_)).trans_lt hSmall
    rw [he]
    exact (hErr j hj (t (j + 1))).1 R hR
  · rw [norm_sub_rev]
    refine (ou_linear_char_replacement Φ K t f g (fun j _ => hmΦ (t (j + 1)))
      (fun j => C j * r) (fun j hj => ?_)).trans_lt hSmall
    simp_rw [he]
    exact (hErr j hj (t (j + 1))).2

end Phi44.Proofs
