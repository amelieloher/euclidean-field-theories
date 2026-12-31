module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time integration of a uniform Gibbs error

Uniform control of the mean absolute error in the stationary spatial law
controls the mean absolute accumulated error over the observation slab.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs

/-- A uniform integrable error in the stationary marginal propagates
to the time integral, with the length of the slab as its factor. -/
public theorem ou_stationary_time_error_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure E}
    {r t δ : ℝ} (hrt : r ≤ t) (X : ℝ → Ω → E) (f : ℝ → E → ℝ)
    (hX : ∀ u ∈ Icc r t, AEMeasurable (X u) P)
    (hstat : ∀ u ∈ Icc r t, P.map (X u) = μ)
    (hjoint : AEStronglyMeasurable (fun (p : ℝ × Ω) => f p.1 (X p.1 p.2))
      ((volume.restrict (Ioc r t)).prod P))
    (hf : ∀ u ∈ Icc r t, Integrable (f u) μ)
    (hδ : ∀ u ∈ Icc r t, (∫ x, |f u x| ∂μ) ≤ δ) :
    let V := fun w => ∫ u in r..t, f u (X u w)
    Integrable V P ∧ (∫ w, |V w| ∂P) ≤ (t - r) * δ := by
  intro V
  let G := fun (p : ℝ × Ω) => f p.1 (X p.1 p.2)
  let I := volume.restrict (Ioc r t)
  have hsection (u : ℝ) (hu : u ∈ Icc r t) : Integrable (fun w => G (u, w)) P := by
    have hh := hf u hu
    rw [← hstat u hu] at hh
    exact hh.comp_aemeasurable (hX u hu)
  have hnorm (u : ℝ) (hu : u ∈ Icc r t) : (∫ w, ‖G (u, w)‖ ∂P) ≤ δ := by
    have hh := (hf u hu).abs.aestronglyMeasurable
    rw [← hstat u hu] at hh
    simp only [Real.norm_eq_abs]
    rw [← integral_map (hX u hu) hh, hstat u hu]
    exact hδ u hu
  have hG : Integrable G (I.prod P) := by
    refine (integrable_prod_iff hjoint).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hsection u (Ioc_subset_Icc_self hu)
    · apply (integrable_const δ).mono' hjoint.norm.integral_prod_right'
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hnorm u (Ioc_subset_Icc_self hu)
  have hV : V = fun w => ∫ u, G (u, w) ∂I := by
    funext w
    exact intervalIntegral.integral_of_le hrt
  have hLeft : Integrable (fun w => ∫ u, G (u, w) ∂I) P := hG.swap.integral_prod_left
  rw [hV]
  refine ⟨hLeft, ?_⟩
  have hG' := hG.norm
  have hL : Integrable (fun w => ∫ u, ‖G (u, w)‖ ∂I) P := hG'.swap.integral_prod_left
  calc
    _ ≤ ∫ w, ∫ u, ‖G (u, w)‖ ∂I ∂P := by
      apply integral_mono hLeft.abs hL
      intro w
      change |∫ u, G (u, w) ∂I| ≤ ∫ u, ‖G (u, w)‖ ∂I
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun u => G (u, w)) (μ := I))
    _ = ∫ u, ∫ w, ‖G (u, w)‖ ∂P ∂I := by
      exact (integral_integral_swap hG'.swap)
    _ ≤ ∫ _u, δ ∂I := by
      apply integral_mono_ae hG'.integral_prod_left (integrable_const δ)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hnorm u (Ioc_subset_Icc_self hu)
    _ = (t - r) * δ := by
      rw [integral_const, show I.real univ = ((volume : Measure ℝ) (Ioc r t)).toReal by
        simp [I, measureReal_def], Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hrt), smul_eq_mul]

end Phi44.Proofs
