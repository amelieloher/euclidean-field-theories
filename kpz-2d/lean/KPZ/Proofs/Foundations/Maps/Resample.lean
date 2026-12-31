module

public import KPZ.Defs.Noise
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space
import KPZ.Proofs.Common.Noise

/-!
# Resampling a regular white noise off a region

`RegularStability`, part (c): for independent
regular white noises `ξ`, `ξ'` under `P` and a measurable region `S`, the noise
`h ↦ ξ(1_S h) + ξ'(1_{Sᶜ} h)` is a regular white noise.

For measurable `S` the map `restrictTest S` is a continuous linear map of norm at most one.
The finite families of the resampled noise are sums of two independent Gaussian vectors,
the covariance is
`⟨1_S h, 1_S h'⟩ + ⟨1_{Sᶜ} h, 1_{Sᶜ} h'⟩ = ⟨h, h'⟩` (the cross terms vanish by independence), and
regularity follows because `restrictTest S ∘ g` is smooth when `g` is.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Maps

variable {l : ℝ≥0∞} {S : Set (ℝ × Plane)}

/-- `restrictTest S` as a continuous linear map, for measurable `S`. -/
private noncomputable def restrictCLM (S : Set (ℝ × Plane)) (hS : MeasurableSet S) :
    NoiseSpace l →L[ℝ] NoiseSpace l :=
  LinearMap.mkContinuous
    { toFun := restrictTest S
      map_add' := KPZ.restrictTest_add hS
      map_smul' := KPZ.restrictTest_smul hS } 1 fun h => by
    simpa using KPZ.norm_restrictTest_le hS h

/-- The two restrictions `1_S h` and `1_{Sᶜ} h` are orthogonal pieces of `h`. -/
private theorem inner_restrictTest_add (hS : MeasurableSet S) (h h' : NoiseSpace l) :
    ⟪restrictTest S h, restrictTest S h'⟫_ℝ + ⟪restrictTest Sᶜ h, restrictTest Sᶜ h'⟫_ℝ =
      ⟪h, h'⟫_ℝ := by
  simp_rw [L2.inner_def]
  rw [← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [KPZ.restrictTest_ae hS h, KPZ.restrictTest_ae hS h', KPZ.restrictTest_ae
    hS.compl h,
    KPZ.restrictTest_ae hS.compl h'] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  by_cases hp : p ∈ S
  · have hp' : p ∉ Sᶜ := not_not.2 hp
    simp [Set.indicator_of_mem hp, Set.indicator_of_notMem hp']
  · have hp' : p ∈ Sᶜ := hp
    simp [Set.indicator_of_notMem hp, Set.indicator_of_mem hp', mul_comm]

section Noise

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ξ ξ' : NoiseSpace l → Ω → ℝ}

omit mΩ in
private theorem measurable_noiseSigma_univ (h : NoiseSpace l) :
    Measurable[noiseSigma ξ Set.univ] (ξ h) := by
  refine measurable_iff_comap_le.2 ?_
  unfold noiseSigma
  exact le_iSup₂_of_le (f := fun (h : NoiseSpace l) (_ : ∀ᵐ p ∂spaceTimeMeasure l,
      p ∉ (Set.univ : Set (ℝ × Plane)) → h p = 0) => MeasurableSpace.comap (ξ h) inferInstance)
    h (Filter.Eventually.of_forall fun p hp => absurd (Set.mem_univ p) hp) le_rfl

omit mΩ in
private theorem measurable_restrict_noiseSigma_univ (I : Finset (NoiseSpace l))
    (T : NoiseSpace l → NoiseSpace l) {ζ : NoiseSpace l → Ω → ℝ} :
    Measurable[noiseSigma ζ Set.univ] fun ω => I.restrict fun t => ζ (T t) ω := by
  let _ : MeasurableSpace Ω := noiseSigma ζ Set.univ
  exact measurable_pi_iff.2 fun i => measurable_noiseSigma_univ _

private theorem indepFun_of_noiseSigma
    (hind : Indep (noiseSigma ξ Set.univ) (noiseSigma ξ' Set.univ) P)
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {F : Ω → β} {G : Ω → γ}
    (hF : Measurable[noiseSigma ξ Set.univ] F) (hG : Measurable[noiseSigma ξ' Set.univ] G) :
    IndepFun F G P :=
  indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hG.comap_le) hF.comap_le

/-- Part (c) of `RegularStability`: the resampled noise is a white noise. -/
public theorem isWhiteNoise_resample (hξ : IsWhiteNoise l ξ P) (hξ' : IsWhiteNoise l ξ' P)
    (hind : Indep (noiseSigma ξ Set.univ) (noiseSigma ξ' Set.univ) P)
    (hS : MeasurableSet S) : IsWhiteNoise l (resampleNoise ξ ξ' S) P := by
  classical
  have hP := hξ.isGaussianProcess.isProbabilityMeasure
  have hmem : ∀ t, MemLp (ξ t) 2 P := fun t => (hξ.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hmem' : ∀ t, MemLp (ξ' t) 2 P := fun t =>
    (hξ'.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  refine ⟨?_, ⟨fun I => ?_⟩, fun h => ?_, fun h h' => ?_⟩
  · have hu : ∀ (T : NoiseSpace l →L[ℝ] NoiseSpace l) (ζ : NoiseSpace l → Ω → ℝ),
        IsWhiteNoise l ζ P → Measurable (Function.uncurry fun h : NoiseSpace l => ζ (T h)) :=
      fun T ζ hζ => by
        have hU : Measurable (fun h : NoiseSpace l => T h) := T.continuous.measurable
        have hp : Measurable (fun p : NoiseSpace l × Ω => (T p.1, p.2)) :=
          (hU.comp measurable_fst).prodMk measurable_snd
        exact hζ.measurable_uncurry.comp hp
    exact (hu (restrictCLM S hS) ξ hξ).add (hu (restrictCLM Sᶜ hS.compl) ξ' hξ')
  · have hA : HasGaussianLaw (fun ω => I.restrict fun t => ξ (restrictTest S t) ω) P :=
      (hξ.isGaussianProcess.comp_right (restrictTest S)).hasGaussianLaw I
    have hB : HasGaussianLaw (fun ω => I.restrict fun t => ξ' (restrictTest Sᶜ t) ω) P :=
      (hξ'.isGaussianProcess.comp_right (restrictTest Sᶜ)).hasGaussianLaw I
    have hAB := indepFun_of_noiseSigma hind
      (F := fun ω => I.restrict fun t => ξ (restrictTest S t) ω)
      (G := fun ω => I.restrict fun t => ξ' (restrictTest Sᶜ t) ω)
      (measurable_restrict_noiseSigma_univ I _) (measurable_restrict_noiseSigma_univ I _)
    exact (IndepFun.hasGaussianLaw hA hB hAB).fun_add
  · have := hξ.integral_eq_zero (restrictTest S h)
    have h' := hξ'.integral_eq_zero (restrictTest Sᶜ h)
    show ∫ ω, (ξ (restrictTest S h) ω + ξ' (restrictTest Sᶜ h) ω) ∂P = 0
    rw [integral_add ((hmem _).integrable (by norm_num)) ((hmem' _).integrable (by norm_num)),
      this, h', add_zero]
  · set a := restrictTest S h
    set b := restrictTest Sᶜ h
    set a' := restrictTest S h'
    set b' := restrictTest Sᶜ h'
    have hx : ∀ (x y : NoiseSpace l), ∫ ω, ξ x ω * ξ' y ω ∂P = 0 := fun x y => by
      rw [(indepFun_of_noiseSigma hind (measurable_noiseSigma_univ x)
        (measurable_noiseSigma_univ y)).integral_fun_mul_eq_mul_integral
        (hmem x).aestronglyMeasurable (hmem' y).aestronglyMeasurable,
        hξ.integral_eq_zero, zero_mul]
    have hy : ∀ (x y : NoiseSpace l), ∫ ω, ξ' x ω * ξ y ω ∂P = 0 := fun x y => by
      simp_rw [mul_comm]
      exact hx y x
    have hexp : (fun ω => (ξ a ω + ξ' b ω) * (ξ a' ω + ξ' b' ω)) =
        fun ω => ξ a ω * ξ a' ω + ξ a ω * ξ' b' ω + ξ' b ω * ξ a' ω + ξ' b ω * ξ' b' ω := by
      funext ω; ring
    show ∫ ω, (ξ a ω + ξ' b ω) * (ξ a' ω + ξ' b' ω) ∂P = _
    rw [hexp, integral_add, integral_add, integral_add, hx, hy, hξ.integral_mul, hξ'.integral_mul,
      add_zero, add_zero, ← inner_restrictTest_add hS h h']
    all_goals first
      | exact (hmem _).integrable_mul (hmem _)
      | exact (hmem _).integrable_mul (hmem' _)
      | exact (hmem' _).integrable_mul (hmem _)
      | exact (hmem' _).integrable_mul (hmem' _)
      | exact ((hmem _).integrable_mul (hmem _)).add ((hmem _).integrable_mul (hmem' _))
      | exact (((hmem _).integrable_mul (hmem _)).add ((hmem _).integrable_mul (hmem' _))).add
          ((hmem' _).integrable_mul (hmem _))

/-- Part (c) of `RegularStability`: the resampled noise is a regular white noise. -/
public theorem isRegularWhiteNoise_resample (hξ : IsRegularWhiteNoise l ξ P)
    (hξ' : IsRegularWhiteNoise l ξ' P)
    (hind : Indep (noiseSigma ξ Set.univ) (noiseSigma ξ' Set.univ) P)
    (hS : MeasurableSet S) : IsRegularWhiteNoise l (resampleNoise ξ ξ' S) P where
  toIsWhiteNoise := isWhiteNoise_resample hξ.toIsWhiteNoise hξ'.toIsWhiteNoise hind hS
  continuous_smooth n g hg := by
    filter_upwards [hξ.continuous_smooth n (fun a => restrictCLM S hS (g a))
      ((restrictCLM S hS).contDiff.comp hg),
      hξ'.continuous_smooth n (fun a => restrictCLM Sᶜ hS.compl (g a))
      ((restrictCLM Sᶜ hS.compl).contDiff.comp hg)] with ω h1 h2
    exact h1.add h2

end Noise

end KPZ.Maps
