module

public import KPZ.Proofs.SHF.Junction.MultiBochner
public import Mathlib.MeasureTheory.Function.L2Space
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Corollary 3.5 of the SHF paper: the law of ends

`paper-shf/sections/03-junction.tex:226–229`: the ends `x₀`, `x_m` enter through
`A = |f|`, `B = |g|` (the signs of `f`, `g` go into `ψ`), and
`β = ∬ A(x) p_T(y-x) B(y) dx dy` (`multiEnds`). Here: `β ≤ ‖A‖² + ‖B‖²`
(`multiEnds_univ_le`), `β > 0` unless `A` or `B` vanishes almost everywhere
(`multiEnds_univ_ne_zero`), `‖ |f| ‖² = ∫ f²` (`multi_lintegral_sq`), and the integrals of the
statement do not see null sets of `f`, `g` (`multi_integral_congr_ends`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- Changing the end functions on null sets does not change the integral over `(ℝ²)^{n+1}`. -/
public theorem multi_integral_congr_ends {n : ℕ} (F ψ : (Fin (n + 1) → Plane) → ℝ)
    {f₁ f₂ g₁ g₂ : Plane → ℝ} (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    ∫ x : Fin (n + 1) → Plane, F x * (f₁ (x 0) * ψ x * g₁ (x (Fin.last n))) =
      ∫ x : Fin (n + 1) → Plane, F x * (f₂ (x 0) * ψ x * g₂ (x (Fin.last n))) := by
  have h0 : ∀ᵐ x : Fin (n + 1) → Plane, f₁ (x 0) = f₂ (x 0) :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 1) => (volume : Measure Plane))
      (i := 0)).eventually hf
  have h1 : ∀ᵐ x : Fin (n + 1) → Plane, g₁ (x (Fin.last n)) = g₂ (x (Fin.last n)) :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 1) => (volume : Measure Plane))
      (i := Fin.last n)).eventually hg
  refine integral_congr_ae ?_
  filter_upwards [h0, h1] with x hx₀ hx₁
  rw [hx₀, hx₁]

/-- `a b ≤ a² + b²`. -/
private theorem multi_mul_le_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := mul_le_mul' h le_rfl
      _ = b ^ 2 := (sq b).symm
      _ ≤ _ := le_add_self
  · calc a * b ≤ a * a := mul_le_mul' le_rfl h
      _ = a ^ 2 := (sq a).symm
      _ ≤ _ := le_self_add

private theorem multi_measurable_heat (T : ℝ) :
    Measurable fun z : Plane × Plane => ENNReal.ofReal (heatKernel T (z.2 - z.1)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

private theorem multi_measurable_heat_left (T : ℝ) (x : Plane) :
    Measurable fun y : Plane => ENNReal.ofReal (heatKernel T (y - x)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

private theorem multi_measurable_heat_right (T : ℝ) (y : Plane) :
    Measurable fun x : Plane => ENNReal.ofReal (heatKernel T (y - x)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold heatKernel
  fun_prop

/-- The total mass of the law of ends: `β ≤ ‖A‖² + ‖B‖²`. -/
public theorem multiEnds_univ_le {A B : Plane → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    {T : ℝ} (hT : 0 < T) :
    multiEnds A B T univ ≤ (∫⁻ x, A x ^ 2) + ∫⁻ y, B y ^ 2 := by
  have hp := multi_measurable_heat T
  have hA2 : Measurable fun z : Plane × Plane =>
      A z.1 ^ 2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
    ((hA.comp measurable_fst).pow_const 2).mul hp
  have hB2 : Measurable fun z : Plane × Plane =>
      B z.2 ^ 2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
    ((hB.comp measurable_snd).pow_const 2).mul hp
  rw [multiEnds, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ z : Plane × Plane, A z.1 * B z.2 * ENNReal.ofReal (heatKernel T (z.2 - z.1))
      ≤ ∫⁻ z : Plane × Plane, A z.1 ^ 2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) +
          B z.2 ^ 2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
        lintegral_mono fun z => by
          rw [← add_mul]
          exact mul_le_mul' (multi_mul_le_sq _ _) le_rfl
    _ = (∫⁻ z : Plane × Plane, A z.1 ^ 2 * ENNReal.ofReal (heatKernel T (z.2 - z.1))) +
          ∫⁻ z : Plane × Plane, B z.2 ^ 2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
        lintegral_add_left hA2 _
    _ = (∫⁻ x, A x ^ 2) + ∫⁻ y, B y ^ 2 := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hA2.aemeasurable,
          lintegral_prod_symm _ hB2.aemeasurable]
        congr 1
        · refine lintegral_congr fun x => ?_
          dsimp only
          rw [lintegral_const_mul _ (multi_measurable_heat_left T x),
            lintegral_heatKernel_sub_right hT, mul_one]
        · refine lintegral_congr fun y => ?_
          dsimp only
          rw [lintegral_const_mul _ (multi_measurable_heat_right T y),
            lintegral_heatKernel_sub_left hT, mul_one]

/-- The law of ends has positive mass unless `A` or `B` vanishes almost everywhere. -/
public theorem multiEnds_univ_ne_zero {A B : Plane → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) {T : ℝ} (hT : 0 < T) (hA0 : ∫⁻ x, A x ^ 2 ≠ 0)
    (hB0 : ∫⁻ y, B y ^ 2 ≠ 0) : multiEnds A B T univ ≠ 0 := by
  have hdens : Measurable fun z : Plane × Plane =>
      A z.1 * B z.2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
    ((hA.comp measurable_fst).mul (hB.comp measurable_snd)).mul (multi_measurable_heat T)
  intro h0
  rw [multiEnds, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_eq_zero_iff hdens] at h0
  have h1 : (fun z : Plane × Plane => A z.1 * B z.2) =ᵐ[volume] 0 := by
    filter_upwards [h0] with z hz
    have hz' : A z.1 * B z.2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) = 0 := hz
    exact (mul_eq_zero.1 hz').resolve_right
      (ENNReal.ofReal_pos.2 (Foundations.HeightHeat.kernel_pos hT _)).ne'
  have h2 : (∫⁻ x, A x) * ∫⁻ y, B y = 0 := by
    rw [← lintegral_prod_mul hA.aemeasurable hB.aemeasurable, ← Measure.volume_eq_prod,
      lintegral_congr_ae h1]
    simp only [Pi.zero_apply, lintegral_zero]
  have hsq {F : Plane → ℝ≥0∞} (hF : Measurable F) (h : ∫⁻ x, F x = 0) :
      ∫⁻ x, F x ^ 2 = 0 := by
    rw [lintegral_eq_zero_iff hF] at h
    rw [lintegral_eq_zero_iff (hF.pow_const 2)]
    filter_upwards [h] with x hx
    have hx' : F x = 0 := hx
    simp only [hx', Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rcases mul_eq_zero.1 h2 with h | h
  · exact hA0 (hsq hA h)
  · exact hB0 (hsq hB h)

/-- `‖ |f| ‖²_{L²} = ∫ f²`. -/
public theorem multi_lintegral_sq {f : Plane → ℝ} (hf : MemLp f 2) :
    ∫⁻ x, ENNReal.ofReal |f x| ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (ae_of_all _ fun x => sq_nonneg (f x))]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `r = ±|r|`. -/
public theorem multi_sign_mul_abs (r : ℝ) : r = (if 0 ≤ r then 1 else -1) * |r| := by
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]
    ring

public theorem multi_abs_sign_le (r : ℝ) : |(if 0 ≤ r then (1 : ℝ) else -1)| ≤ 1 := by
  split_ifs <;> simp

end KPZ.SHF
