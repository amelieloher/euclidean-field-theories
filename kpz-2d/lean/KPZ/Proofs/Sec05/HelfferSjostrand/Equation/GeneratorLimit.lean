module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Moments

/-!
# Passing the tangent quotient through the expectation

The differentiated semigroup has polynomial growth in the height. Cauchy–Schwarz
pairs this with mean-square convergence of the initial tangent quotient in (2.4).
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Equation

variable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [IsProbabilityMeasure P] in
private theorem cauchy {g h : Ω → ℝ≥0∞} (hg : AEMeasurable g P) (hh : AEMeasurable h P) :
    (∫⁻ ω, g ω * h ω ∂P) ≤ (∫⁻ ω, g ω ^ 2 ∂P) ^ (1 / 2 : ℝ) *
      (∫⁻ ω, h ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have hc : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq P hc hg hh
  simpa only [Pi.mul_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    using H

private theorem lintegral_one_le_square (g : Ω → ℝ≥0∞) (hg : AEMeasurable g P) :
    (∫⁻ ω, g ω ∂P) ≤ (∫⁻ ω, g ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  simpa only [mul_one, one_pow, lintegral_one, measure_univ, ENNReal.one_rpow]
    using cauchy hg (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable

private theorem tendsto_root {f : Filter ι} {u : ι → ℝ≥0∞}
    (hu : Tendsto u f (𝓝 0)) :
    Tendsto (fun q => u q ^ (1 / 2 : ℝ)) f (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    using ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ℝ≥0∞)).comp hu

private theorem expected_value_converges {f : Filter ι} {Z : ι → Ω → ℝ} {a : ℝ}
    (hZ : ∀ᶠ i in f, Integrable (Z i) P)
    (hlim : Tendsto (fun i => ∫⁻ ω, ‖Z i ω - a‖ₑ ^ 2 ∂P) f (𝓝 0)) :
    Tendsto (fun i => ∫ ω, Z i ω ∂P) f (𝓝 a) := by
  have hL : Tendsto (fun i => ∫⁻ ω, ‖Z i ω - a‖ₑ ∂P) f (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_root hlim)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hZ] with i hi
    have hm : AEMeasurable (fun ω => ‖Z i ω - a‖ₑ) P :=
      (hi.sub (integrable_const a)).aemeasurable.enorm
    exact lintegral_one_le_square _ hm
  have H := tendsto_integral_of_L1 (fun _ => a) aestronglyMeasurable_const hZ hL
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using H

omit [SecondCountableTopology E] in
/-- Polynomial growth in the initial height gives integrability on a fixed direction. -/
public theorem integrable_fixed_direction {X : Ω → E} (hX : Measurable X)
    {F : E → E →L[ℝ] ℝ} (hFc : Continuous F)
    {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (hF : ∀ u, ‖F u‖ ≤ C * (1 + ‖u‖) ^ N)
    (hx : (∫⁻ ω, ‖X ω‖ₑ ^ N ∂P) < ⊤) (a : E) :
    Integrable (fun ω => F (X ω) a) P := by
  have hm : Measurable (fun ω => F (X ω) a) :=
    ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp hFc).measurable.comp hX
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have H : ∀ ω, ‖F (X ω) a‖ ≤ (C * ‖a‖) * (1 + ‖X ω‖) ^ N := by
    intro ω
    rw [mul_comm C ‖a‖, mul_assoc]
    exact ((F (X ω)).le_opNorm a).trans (by rw [mul_comm]; gcongr; exact hF _)
  have he := lintegral_polynomial_bound (P := P)
    (mul_nonneg hC (norm_nonneg a)) N 1 hX (ae_of_all _ H)
  simp only [pow_one, mul_one] at he
  exact he.trans_lt (by finiteness)

omit [SecondCountableTopology E] in
private theorem norm_field_square_bound {X : ι → Ω → E} (hX : ∀ i, Measurable (X i))
    {F : E → E →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hF : ∀ u, ‖F u‖ ≤ C * (1 + ‖u‖) ^ N) {f : Filter ι} {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hb : ∀ᶠ i in f, ∫⁻ ω, ‖X i ω‖ₑ ^ (N * 2) ∂P ≤ M) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ i in f, ∫⁻ ω, ‖F (X i ω)‖ₑ ^ 2 ∂P ≤ B := by
  refine ⟨ENNReal.ofReal ((C * 2 ^ N) ^ 2) * (1 + M), by finiteness, ?_⟩
  exact hb.mono fun i hi => (lintegral_polynomial_bound hC N 2 (hX i)
    (Z := fun ω => F (X i ω)) (ae_of_all _ fun _ => hF _)).trans (by gcongr)

omit [SecondCountableTopology E] in
/-- The mean of the semigroup derivative evaluated on the tangent quotient converges
to the derivative at the starting height evaluated on the spatial drift. -/
public theorem expected_tangent_limit {f : Filter ι} [f.IsCountablyGenerated]
    {X A : ι → Ω → E} {u a : E} (hX : ∀ i, Measurable (X i))
    (hA : ∀ᶠ i in f, AEMeasurable (A i) P)
    (hXu : TendstoInMeasure P X f (fun _ => u))
    (hAa : Tendsto (fun i => ∫⁻ ω, ‖A i ω - a‖ₑ ^ 2 ∂P) f (𝓝 0))
    {F : E → E →L[ℝ] ℝ} (hFc : Continuous F) {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hF : ∀ u, ‖F u‖ ≤ C * (1 + ‖u‖) ^ N)
    (hM : ∀ p : ℕ, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ i in f, ∫⁻ ω, ‖X i ω‖ₑ ^ p ∂P ≤ M)
    (hInt : ∀ᶠ i in f, Integrable (fun ω => F (X i ω) (A i ω)) P) :
    Tendsto (fun i => ∫ ω, F (X i ω) (A i ω) ∂P) f (𝓝 (F u a)) := by
  let G (x : E) := F x a
  have hGc : Continuous G := (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp hFc
  have hZb (x : E) : ‖G x - G u‖ ≤ (C * ‖a‖ + ‖G u‖) * (1 + ‖x‖) ^ N := by
    have H := ((F x).le_opNorm a).trans (mul_le_mul_of_nonneg_right (hF x) (norm_nonneg _))
    apply (norm_sub_le _ _).trans
    rw [add_mul]
    refine add_le_add (H.trans_eq (by ring)) ?_
    exact le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  obtain ⟨M, hM', hMb⟩ := hM (N * 4)
  have h4 : ∀ᶠ i in f, ∫⁻ ω, ‖G (X i ω) - G u‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (((C * ‖a‖ + ‖G u‖) * 2 ^ N) ^ 4) * (1 + M) :=
    hMb.mono fun i hi => (lintegral_polynomial_bound (by positivity) N 4 (hX i)
      (Z := fun ω => G (X i ω) - G u) (ae_of_all _ fun _ => hZb _)).trans (by gcongr)
  have hGL := square_tendsto_of_probability hXu hGc (fun i => hGc.measurable.comp (hX i))
    measurable_const (by finiteness) h4
  obtain ⟨M₁, hM₁, hM₁b⟩ := hM N
  have hGint : ∀ᶠ i in f, Integrable (fun ω => G (X i ω)) P :=
    hM₁b.mono fun i hi => integrable_fixed_direction (hX i) hFc hC N hF
      (hi.trans_lt hM₁.lt_top) a
  have hGlim := expected_value_converges hGint hGL
  obtain ⟨M₂, hM₂, hM₂b⟩ := hM (N * 2)
  obtain ⟨B, hB, hBb⟩ := norm_field_square_bound hX hC N hF hM₂ hM₂b
  have hprod : Tendsto (fun i => B ^ (1 / 2 : ℝ) *
      (∫⁻ ω, ‖A i ω - a‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ)) f (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (tendsto_root hAa)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) hB))
  have herror : Tendsto (fun i => ∫⁻ ω, ‖F (X i ω) (A i ω) - G (X i ω)‖ₑ ∂P) f (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hA, hBb] with i hi hb
    let V (ω : Ω) := ‖F (X i ω)‖ₑ
    let W (ω : Ω) := ‖A i ω - a‖ₑ
    have hV : Measurable V := (continuous_enorm.comp hFc).measurable.comp (hX i)
    have hW : AEMeasurable W P := (hi.sub_const a).enorm
    calc
      _ ≤ ∫⁻ ω, V ω * W ω ∂P := lintegral_mono fun ω => by
        have h := (F (X i ω)).le_opNorm (A i ω - a)
        rw [map_sub] at h
        have H := ENNReal.ofReal_le_ofReal h
        simpa only [G, V, W, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] using H
      _ ≤ _ := (cauchy hV.aemeasurable hW).trans (by gcongr)
  have hlim : Tendsto (fun i => (∫ ω, F (X i ω) (A i ω) ∂P) - ∫ ω, G (X i ω) ∂P)
      f (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp herror
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hreal
    filter_upwards [hInt, hGint] with i hi hg
    rw [← integral_sub hi hg]
    have H := enorm_integral_le_lintegral_enorm
      (μ := P) (fun ω => F (X i ω) (A i ω) - G (X i ω))
    have hg' : Integrable (fun ω => F (X i ω) (A i ω) - G (X i ω)) P := hi.sub hg
    have hfin := hg'.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hfin
    simpa only [Function.comp_def, toReal_enorm] using ENNReal.toReal_mono hfin.ne H
  simpa only [sub_add_cancel, zero_add] using hlim.add hGlim

end KPZ.HelfferSjostrand.Equation
