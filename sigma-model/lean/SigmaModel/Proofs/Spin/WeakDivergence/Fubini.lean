module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Conditional integrability from an integral disintegration identity

For the weak test at L3597–L3602, the disintegration is specified by its
integral identity. Nonnegative integrable tests have integrable sections
almost everywhere, even without a separate kernel measurability hypothesis.
-/

public section

open MeasureTheory

namespace SigmaModel.SpinWeakDivergenceProof

private theorem mass_one {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (π : X → Measure S)
    (hF : ∀ h : S × X → ℝ, Integrable h μ →
      (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q, v) ∂π v) ∂μ.map Prod.snd) :
    (fun v => ∫ _ : S, (1 : ℝ) ∂π v) =ᵐ[μ.map Prod.snd] fun _ => 1 := by
  let ν := μ.map Prod.snd
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.map_apply measurable_snd]⟩
  let m := fun v => ∫ _ : S, (1 : ℝ) ∂π v
  have hm : ∫ v, m v ∂ν = 1 := by
    simpa [ν, m] using (hF (fun _ => 1) (integrable_const 1)).symm
  have hmi : Integrable m ν := Integrable.of_integral_ne_zero (by rw [hm]; norm_num)
  refine hmi.ae_eq_of_forall_setIntegral_eq m (fun _ => 1) (integrable_const 1) ?_
  intro s hs _
  let f : X → ℝ := s.indicator (fun _ => 1)
  have hf : Integrable f ν := (integrable_const 1).indicator hs
  have hfp : Integrable (fun q : S × X => f q.2) μ :=
    hf.comp_aemeasurable measurable_snd.aemeasurable
  have he := hF _ hfp
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable] at he
  calc
    (∫ v in s, m v ∂ν) = ∫ v, s.indicator m v ∂ν := (integral_indicator hs).symm
    _ = ∫ v, (∫ q : S, f v ∂π v) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with v
      by_cases hv : v ∈ s <;> simp [f, m, hv]
    _ = ∫ v, f v ∂ν := he.symm
    _ = ∫ v in s, (1 : ℝ) ∂ν := integral_indicator hs

/-- Nonnegative integrable tests disintegrate into integrable sections almost everywhere. -/
theorem nonnegative_disintegration {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure (S × X)) [IsProbabilityMeasure μ] (π : X → Measure S)
    (hF : ∀ h : S × X → ℝ, Integrable h μ →
      (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q, v) ∂π v) ∂μ.map Prod.snd)
    {h : S × X → ℝ} (hi : Integrable h μ) (hn : ∀ q, 0 ≤ h q) :
    (∀ᵐ v ∂μ.map Prod.snd, Integrable (fun q => h (q, v)) (π v)) ∧
      Integrable (fun v => ∫ q, h (q, v) ∂π v) (μ.map Prod.snd) := by
  let ν := μ.map Prod.snd
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.map_apply measurable_snd]⟩
  let J := fun c : ℝ => fun v => ∫ q, (h (q, v) + c) ∂π v
  have hJ (c : ℝ) : ∫ v, J c v ∂ν = (∫ q, h q ∂μ) + c := by
    rw [← hF (fun q => h q + c) (hi.add (integrable_const c)),
      integral_add hi (integrable_const c)]
    simp
  have hJi (c : ℝ) (hc : 0 < c) : Integrable (J c) ν := by
    apply Integrable.of_integral_ne_zero
    rw [hJ]
    exact (add_pos_of_nonneg_of_pos (integral_nonneg hn) hc).ne'
  have hdiff : Integrable (fun v => J 2 v - J 1 v) ν :=
    (hJi 2 (by norm_num)).sub (hJi 1 (by norm_num))
  have hm := mass_one μ π hF
  have hpt : ∀ᵐ v ∂ν, J 2 v - J 1 v ≤ 1 := by
    filter_upwards [hm] with v hv
    have : IsFiniteMeasure (π v) :=
      ((integrable_const_iff (c := (1 : ℝ))).1
        (Integrable.of_integral_ne_zero (by rw [hv]; norm_num))).resolve_left one_ne_zero
    by_cases hh : Integrable (fun q => h (q, v)) (π v)
    · dsimp [J]
      rw [integral_add hh (integrable_const 2), integral_add hh (integrable_const 1)]
      rw [integral_const] at hv
      simp only [integral_const, smul_eq_mul, mul_one] at *
      linarith
    · have hbad (c : ℝ) : ¬ Integrable (fun q => h (q, v) + c) (π v) := by
        intro hc
        apply hh
        exact (hc.sub (integrable_const c)).congr (Filter.Eventually.of_forall fun q =>
          show h (q, v) + c - c = h (q, v) from add_sub_cancel_right _ _)
      simp [J, integral_undef (hbad 2), integral_undef (hbad 1)]
  have hz : (fun v => 1 - (J 2 v - J 1 v)) =ᵐ[ν] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (f := fun v => 1 - (J 2 v - J 1 v))
      (hpt.mono fun v hv => sub_nonneg.mpr hv) ((integrable_const 1).sub hdiff)).mp
    rw [integral_sub (integrable_const 1) hdiff,
      integral_sub (hJi 2 (by norm_num)) (hJi 1 (by norm_num)), hJ, hJ]
    simp
    ring
  have hsec : ∀ᵐ v ∂ν, Integrable (fun q => h (q, v)) (π v) := by
    filter_upwards [hm, hz] with v hv he
    have : IsFiniteMeasure (π v) :=
      ((integrable_const_iff (c := (1 : ℝ))).1
        (Integrable.of_integral_ne_zero (by rw [hv]; norm_num))).resolve_left one_ne_zero
    by_contra hh
    have hbad (c : ℝ) : ¬ Integrable (fun q => h (q, v) + c) (π v) := by
      intro hc
      apply hh
      exact (hc.sub (integrable_const c)).congr (Filter.Eventually.of_forall fun q =>
          show h (q, v) + c - c = h (q, v) from add_sub_cancel_right _ _)
    simp [J, integral_undef (hbad 2), integral_undef (hbad 1)] at he
  refine ⟨hsec, ((hJi 1 zero_lt_one).sub (integrable_const 1)).congr ?_⟩
  filter_upwards [hm, hsec] with v hv hh
  have : IsFiniteMeasure (π v) :=
    ((integrable_const_iff (c := (1 : ℝ))).1
      (Integrable.of_integral_ne_zero (by rw [hv]; norm_num))).resolve_left one_ne_zero
  dsimp [J]
  rw [integral_add hh (integrable_const 1), hv, add_sub_cancel_right]

end SigmaModel.SpinWeakDivergenceProof


