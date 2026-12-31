module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Maps.CameronMartinFinite
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Regular white noise shifted by a Cameron–Martin direction

`RegularStability`, part (b): for a regular
white noise `ξ` under `P` and `f ∈ H`, the shifted noise `ξ + ⟨f, ·⟩` is a regular white noise under
`Q = e^{-ξ(f) - ‖f‖²/2} P`.

The finite-dimensional Cameron–Martin theorem (`KPZ.Maps.map_restrict_add_covariance`)
applied to `X = -ξ(f)` gives
`Law_Q(ξ + ⟨f, ·⟩)|_J = Law_P(ξ)|_J` for every finite `J ⊆ H`. Total mass, Gaussianity, mean and
covariance of the shifted noise follow from this equality of finite-dimensional laws, and
regularity from `Q ≪ P`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Maps

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The Cameron–Martin measure `e^{-ξ(f) - ‖f‖²/2} P`. -/
@[expose] public noncomputable def cmMeasure (ξ : NoiseSpace l → Ω → ℝ) (P : Measure Ω) (f : NoiseSpace l) :
    Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal (Real.exp (-ξ f ω - ‖f‖ ^ 2 / 2))

private theorem measurable_noise (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) :
    Measurable (ξ h) :=
  hξ.measurable_uncurry.of_uncurry_left (x := h)

/-- Cameron–Martin for the finite families of a white noise. -/
private theorem map_shift_eq (hξ : IsWhiteNoise l ξ P) (f : NoiseSpace l)
    (J : Finset (NoiseSpace l)) :
    (cmMeasure ξ P f).map (fun ω => J.restrict fun t => ξ t ω + ⟪f, t⟫_ℝ) =
      P.map (fun ω => J.restrict fun t => ξ t ω) := by
  have hg := hξ.isGaussianProcess
  have hmem : ∀ t, MemLp (ξ t) 2 P := fun t => (hg.hasGaussianLaw_eval t).memLp_two
  have hX : MemLp (fun ω => -ξ f ω) 2 P := (hmem f).neg
  have hXg : hX.toLp (fun ω => -ξ f ω) ∈ valueSpan ξ P := by
    have : hX.toLp (fun ω => -ξ f ω) = -(hmem f).toLp (ξ f) := by
      refine Lp.ext (hX.coeFn_toLp.trans ?_)
      filter_upwards [Lp.coeFn_neg ((hmem f).toLp (ξ f)), (hmem f).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.neg_apply, h2]
    rw [this]
    exact neg_mem (toLp_mem_valueSpan _)
  have hv : ∫ ω, (-ξ f ω) ^ 2 ∂P = ‖f‖ ^ 2 :=
    calc ∫ ω, (-ξ f ω) ^ 2 ∂P = ∫ ω, ξ f ω * ξ f ω ∂P := by simp_rw [neg_sq, sq]
      _ = ⟪f, f⟫_ℝ := hξ.integral_mul f f
      _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f
  have hc : ∀ t, ∫ ω, ξ t ω * (-ξ f ω) ∂P = -⟪f, t⟫_ℝ := fun t => by
    simp_rw [mul_neg]
    rw [integral_neg, hξ.integral_mul, real_inner_comm]
  have key := map_restrict_add_covariance (g := ξ) (X := fun ω => -ξ f ω) hg hξ.integral_eq_zero
    (measurable_noise hξ) hX hXg J
  simp_rw [hc, hv] at key
  have hR : Measurable fun ω => J.restrict fun t => ξ t ω :=
    (Finset.measurable_restrict J).comp (Measurable.of_eval (measurable_noise hξ))
  have hs : Measurable fun x : J → ℝ => x + J.restrict fun t => ⟪f, t⟫_ℝ :=
    measurable_id.add_const _
  have hcm : cmMeasure ξ P f = P.withDensity fun ω =>
      ENNReal.ofReal (Real.exp (-ξ f ω - ‖f‖ ^ 2 / 2)) := rfl
  have key' : P.map (fun ω => J.restrict fun t => ξ t ω - ⟪f, t⟫_ℝ) =
      (cmMeasure ξ P f).map (fun ω => J.restrict fun t => ξ t ω) := by
    rw [hcm]
    simpa [sub_eq_add_neg] using key
  have hR' : Measurable fun ω => J.restrict fun t => ξ t ω - ⟪f, t⟫_ℝ :=
    (Finset.measurable_restrict J).comp
      (Measurable.of_eval fun t => (measurable_noise hξ t).sub_const _)
  have e1 : (fun ω => J.restrict fun t => ξ t ω + ⟪f, t⟫_ℝ) =
      (fun x : J → ℝ => x + J.restrict fun t => ⟪f, t⟫_ℝ) ∘ fun ω => J.restrict fun t => ξ t ω :=
    rfl
  have e2 : (fun x : J → ℝ => x + J.restrict fun t => ⟪f, t⟫_ℝ) ∘
      (fun ω => J.restrict fun t => ξ t ω - ⟪f, t⟫_ℝ) = fun ω => J.restrict fun t => ξ t ω := by
    funext ω
    funext i
    simp [Finset.restrict_def]
  rw [e1, ← Measure.map_map hs hR, ← key', Measure.map_map hs hR', e2]

private theorem integral_cm (hξ : IsWhiteNoise l ξ P) (f : NoiseSpace l)
    (J : Finset (NoiseSpace l)) (F : (J → ℝ) → ℝ) (hF : Measurable F) :
    ∫ ω, F (J.restrict fun t => ξ t ω + ⟪f, t⟫_ℝ) ∂(cmMeasure ξ P f) =
      ∫ ω, F (J.restrict fun t => ξ t ω) ∂P := by
  have hm : Measurable fun ω => J.restrict fun t => ξ t ω + ⟪f, t⟫_ℝ :=
    (Finset.measurable_restrict _).comp
      (Measurable.of_eval fun t => (measurable_noise hξ t).add_const _)
  have hm' : Measurable fun ω => J.restrict fun t => ξ t ω :=
    (Finset.measurable_restrict _).comp (Measurable.of_eval (measurable_noise hξ))
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, map_shift_eq hξ f J,
    integral_map hm'.aemeasurable hF.aestronglyMeasurable]

/-- Part (b) of `RegularStability`: under the Cameron–Martin measure, `ξ + ⟨f, ·⟩` is a white noise. -/
public theorem isWhiteNoise_shift (hξ : IsWhiteNoise l ξ P) (f : NoiseSpace l) :
    IsWhiteNoise l (shiftNoise ξ f) (cmMeasure ξ P f) := by
  classical
  have hP := hξ.isGaussianProcess.isProbabilityMeasure
  have hm : ∀ J : Finset (NoiseSpace l),
      Measurable fun ω => J.restrict fun t => ξ t ω + ⟪f, t⟫_ℝ := fun J =>
    (Finset.measurable_restrict _).comp
      (Measurable.of_eval fun t => (measurable_noise hξ t).add_const _)
  refine ⟨?_, ⟨fun J => ⟨(hm J).aemeasurable, ?_⟩⟩, fun h => ?_, fun h h' => ?_⟩
  · have hc : Measurable fun p : NoiseSpace l × Ω => ⟪f, p.1⟫_ℝ :=
      (continuous_const.inner continuous_id).measurable.comp measurable_fst
    exact hξ.measurable_uncurry.add hc
  · rw [show (fun ω => J.restrict fun t => shiftNoise ξ f t ω) =
      fun ω => J.restrict fun t => ξ t ω + ⟪f, t⟫_ℝ from rfl, map_shift_eq hξ f J]
    exact (hξ.isGaussianProcess.hasGaussianLaw J).isGaussian_map
  · have := integral_cm hξ f {h} (fun x => x ⟨h, by simp⟩) (measurable_pi_apply _)
    simpa [shiftNoise, hξ.integral_eq_zero] using this
  · have := integral_cm hξ f {h, h'} (fun x => x ⟨h, by simp⟩ * x ⟨h', by simp⟩)
      (by fun_prop)
    simpa [shiftNoise, hξ.integral_mul] using this

/-- Part (b) of `RegularStability`: under the Cameron–Martin measure, `ξ + ⟨f, ·⟩` is a regular
white noise. -/
public theorem isRegularWhiteNoise_shift (hξ : IsRegularWhiteNoise l ξ P) (f : NoiseSpace l) :
    IsRegularWhiteNoise l (shiftNoise ξ f) (cmMeasure ξ P f) where
  toIsWhiteNoise := isWhiteNoise_shift hξ.toIsWhiteNoise f
  continuous_smooth n g hg := by
    have hac : cmMeasure ξ P f ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hac.ae_le (hξ.continuous_smooth n g hg)] with ω hω
    exact hω.add (continuous_const.inner hg.continuous)

end KPZ.Maps
