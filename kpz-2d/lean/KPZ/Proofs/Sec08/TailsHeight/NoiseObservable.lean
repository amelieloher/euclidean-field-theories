module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Law.Approx
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw

/-!
# The joint law of a fixed weight and an averaged weight

For the translation in Step 3 of the proof of Lemma 8.2, the value at a single frozen
position and the integral over the shifted positions must be compared jointly.
A countable dense set of tests represents both observables.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KPZ.TailsHeight

open Foundations.Law

private noncomputable def massOfCoordinates {l : ℝ≥0∞}
    {U : Type*} [MeasurableSpace U] (μ : Measure U) (f : U → NoiseSpace l) (c : ℝ)
    (z : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ u, limsup (fun n => ENNReal.ofReal (Real.exp (z (sel f n u) - c))) atTop ∂μ

private theorem measurable_massOfCoordinates {l : ℝ≥0∞}
    {U : Type*} [MeasurableSpace U] (μ : Measure U) [SFinite μ]
    {f : U → NoiseSpace l} (hf : Measurable f) (c : ℝ) :
    Measurable (massOfCoordinates μ f c) := by
  have he : Measurable fun p : (ℕ → ℝ) × ℕ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact (Measurable.limsup fun n => ENNReal.measurable_ofReal.comp
    (((he.comp (measurable_fst.prodMk ((measurable_sel hf n).comp measurable_snd))).sub_const c).exp)
    ).lintegral_prod_right'

private theorem ae_massOfCoordinates {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] {f : U → NoiseSpace l} (hf : Measurable f) (c : ℝ) :
    (fun ω => ∫⁻ u, ENNReal.ofReal (Real.exp (ξ (f u) ω - c)) ∂μ) =ᵐ[P]
      fun ω => massOfCoordinates μ f c (fun n => ξ (dense l n) ω) := by
  filter_upwards [ae_tendsto_sel hξ μ hf] with ω hω
  apply lintegral_congr_ae
  filter_upwards [hω] with u hu
  exact ((ENNReal.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp (hu.sub_const c))).limsup_eq.symm

/-- Two white noises give the same joint expectations of a fixed weight and a mass with a
deterministic prior. -/
public theorem lintegral_weight_mass_eq {l : ℝ≥0∞} {Ω Ω' : Type} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace l → Ω' → ℝ}
    (hξ : IsWhiteNoise l ξ P) (hξ' : IsWhiteNoise l ξ' P')
    {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    {f : U → NoiseSpace l} (hf : Measurable f) (f₀ : NoiseSpace l) (c : ℝ)
    {k : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ ω, k (ENNReal.ofReal (Real.exp (ξ f₀ ω - c)),
      ∫⁻ u, ENNReal.ofReal (Real.exp (ξ (f u) ω - c)) ∂μ) ∂P) =
    ∫⁻ ω, k (ENNReal.ofReal (Real.exp (ξ' f₀ ω - c)),
      ∫⁻ u, ENNReal.ofReal (Real.exp (ξ' (f u) ω - c)) ∂μ) ∂P' := by
  let tests : ℕ → NoiseSpace l
    | 0 => f₀
    | j + 1 => dense l j
  let e (ω : Ω) : ℕ → ℝ := fun n => ξ (tests n) ω
  let e' (ω : Ω') : ℕ → ℝ := fun n => ξ' (tests n) ω
  have he : Measurable e := Measurable.of_eval fun _ => hξ.measurable_uncurry.of_uncurry_left
  have he' : Measurable e' := Measurable.of_eval fun _ => hξ'.measurable_uncurry.of_uncurry_left
  have hmap : P.map e = P'.map e' := by
    have hh := Foundations.noiseLaw l Ω P ξ hξ Ω' P' ξ' hξ'
    let proj (z : NoiseSpace l → ℝ) (n : ℕ) := z (tests n)
    have hproj : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
    have h₀ : Measurable (fun (ω : Ω) (h : NoiseSpace l) => ξ h ω) :=
      Measurable.of_eval fun _ => hξ.measurable_uncurry.of_uncurry_left
    have h₁ : Measurable (fun (ω : Ω') (h : NoiseSpace l) => ξ' h ω) :=
      Measurable.of_eval fun _ => hξ'.measurable_uncurry.of_uncurry_left
    change P.map (proj ∘ (fun (ω : Ω) (h : NoiseSpace l) => ξ h ω)) =
      P'.map (proj ∘ (fun (ω : Ω') (h : NoiseSpace l) => ξ' h ω))
    rw [← Measure.map_map hproj h₀, ← Measure.map_map hproj h₁, hh]
  let obs (z : ℕ → ℝ) := k (ENNReal.ofReal (Real.exp (z 0 - c)),
    massOfCoordinates μ f c (fun j => z (j + 1)))
  have hzero : Measurable (fun z : ℕ → ℝ => z 0) := measurable_pi_apply (0 : ℕ)
  have hobs : Measurable obs := hk.comp
    ((ENNReal.measurable_ofReal.comp ((hzero.sub_const c).exp)).prodMk
      ((measurable_massOfCoordinates μ hf c).comp
        (Measurable.of_eval fun _ => measurable_pi_apply _)))
  calc
    _ = ∫⁻ ω, obs (e ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_massOfCoordinates hξ μ hf c] with ω hω
      simp only [obs, e, tests]
      rw [hω]
    _ = ∫⁻ z, obs z ∂P.map e := (lintegral_map hobs he).symm
    _ = ∫⁻ z, obs z ∂P'.map e' := by rw [hmap]
    _ = ∫⁻ ω, obs (e' ω) ∂P' := lintegral_map hobs he'
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_massOfCoordinates hξ' μ hf c] with ω hω
      simp only [obs, e', tests]
      rw [hω]

end KPZ.TailsHeight
