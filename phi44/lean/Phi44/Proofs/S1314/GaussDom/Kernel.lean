module

public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Ring

/-!
# Cauchy–Schwarz for Gaussian crossing factors

For the FSS argument cited at paper line 4611, a product of scalar
Gaussian crossing kernels has an integral representation using independent
Gaussian factors. This gives the reflection Cauchy–Schwarz
inequality for nonnegative half densities.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GaussDom

/-- One factor of the real Gaussian representation of a crossing bond. -/
private noncomputable def gaussianFactor (J u z : ℝ) : ℝ :=
  √(√(2 * J / Real.pi)) * Real.exp (-J * (u - z)^2)

private theorem gaussianFactor_nonneg (J u z : ℝ) : 0 ≤ gaussianFactor J u z := by
  unfold gaussianFactor
  positivity

private theorem gaussianFactor_mul_eq {J : ℝ} (u v z : ℝ) :
    gaussianFactor J u z * gaussianFactor J v z =
      (√(2 * J / Real.pi) * Real.exp (-(J / 2) * (u - v)^2)) *
        Real.exp (-(2 * J) * (z + (-(u + v) / 2))^2) := by
  have hr : 0 ≤ √(2 * J / Real.pi) := Real.sqrt_nonneg _
  have hs := Real.mul_self_sqrt hr
  have he : -J * (u - z)^2 + -J * (v - z)^2 =
      -(J / 2) * (u - v)^2 + -(2 * J) * (z + (-(u + v) / 2))^2 := by ring
  unfold gaussianFactor
  rw [mul_mul_mul_comm, hs, ← Real.exp_add, he, Real.exp_add, mul_assoc]

private theorem integrable_gaussianFactor_mul {J : ℝ} (hJ : 0 < J) (u v : ℝ) :
    Integrable (fun z => gaussianFactor J u z * gaussianFactor J v z) volume := by
  simp_rw [gaussianFactor_mul_eq]
  have hg := integrable_exp_neg_mul_sq (b := 2 * J) (by positivity)
  exact (hg.comp_add_right _).const_mul _

private theorem integral_gaussianFactor_mul {J : ℝ} (hJ : 0 < J) (u v : ℝ) :
    (∫ z, gaussianFactor J u z * gaussianFactor J v z) =
      Real.exp (-(J / 2) * (u - v)^2) := by
  simp_rw [gaussianFactor_mul_eq]
  rw [integral_const_mul, integral_add_right_eq_self
    (fun z : ℝ => Real.exp (-(2 * J) * z^2)), integral_gaussian]
  have hp := Real.pi_pos
  have ht : 0 < 2 * J := by positivity
  have hnorm : √(2 * J / Real.pi) * √(Real.pi / (2 * J)) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show 2 * J / Real.pi * (Real.pi / (2 * J)) = 1 by
      field_simp, Real.sqrt_one]
  rw [mul_right_comm, hnorm, one_mul]

/-- Factorization with one independent real coordinate for each crossing label. -/
private theorem integral_prod_gaussianFactor_mul {B : Type*} [Fintype B] {J : ℝ} (hJ : 0 < J)
    (u v : B → ℝ) :
    (∫ z : B → ℝ, (∏ b, gaussianFactor J (u b) (z b)) *
        (∏ b, gaussianFactor J (v b) (z b))) =
      Real.exp (-(J / 2) * ∑ b, (u b - v b)^2) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun b z => gaussianFactor J (u b) z * gaussianFactor J (v b) z)]
  simp_rw [integral_gaussianFactor_mul hJ, Finset.mul_sum, Real.exp_sum]

private theorem integrable_prod_gaussianFactor_mul {B : Type*} [Fintype B] {J : ℝ} (hJ : 0 < J)
    (u v : B → ℝ) :
    Integrable (fun z : B → ℝ => (∏ b, gaussianFactor J (u b) (z b)) *
      (∏ b, gaussianFactor J (v b) (z b))) volume := by
  simp_rw [← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun b => integrable_gaussianFactor_mul hJ (u b) (v b))

section Factorization

variable {W : Type*} [Fintype W]

private noncomputable def crossingFeature (a u : W → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianFactor 1 (a i) (u i))

private theorem measurable_crossingFeature :
    Measurable (fun p : (W → ℝ) × (W → ℝ) => crossingFeature p.1 p.2) := by
  unfold crossingFeature gaussianFactor
  fun_prop

private theorem measurable_crossingFeature_apply {Ω : Type*} [MeasurableSpace Ω]
    {a b : Ω → (W → ℝ)} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p => crossingFeature (a p) (b p)) := by
  change Measurable ((fun p : (W → ℝ) × (W → ℝ) => crossingFeature p.1 p.2) ∘
    fun p : Ω => (a p, b p))
  exact Measurable.comp (measurable_crossingFeature (W := W)) (ha.prodMk hb)

private theorem lintegral_crossingFeature_mul (a b : W → ℝ) :
    ∫⁻ u, crossingFeature a u * crossingFeature b u ∂volume =
      ENNReal.ofReal (Real.exp (-(∑ i, (a i - b i) ^ 2) / 2)) := by
  simp only [crossingFeature]
  simp_rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => gaussianFactor_nonneg 1 (a i) _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_prod_gaussianFactor_mul one_pos a b)
    (Filter.Eventually.of_forall fun u => mul_nonneg
      (Finset.prod_nonneg fun i _ => gaussianFactor_nonneg 1 (a i) (u i))
      (Finset.prod_nonneg fun i _ => gaussianFactor_nonneg 1 (b i) (u i))),
    integral_prod_gaussianFactor_mul one_pos]
  congr 2
  ring

end Factorization

section CauchySchwarz

variable {Ω W : Type*} [MeasurableSpace Ω] [Fintype W]

/-- The extended pairing of half densities in the midpoint reflection argument
in the FSS argument. The index type `W` labels the crossing bonds. -/
@[expose] noncomputable def gaussianReflectionPair (μ : Measure Ω) [SFinite μ]
    (read : Ω → (W → ℝ)) (f g : Ω → ℝ≥0∞)
    (_hread : Measurable read) (_hf : Measurable f) (_hg : Measurable g) : ℝ≥0∞ :=
  ∫⁻ p, f p.1 * g p.2 * ENNReal.ofReal
    (Real.exp (-(∑ i, (read p.1 i - read p.2 i) ^ 2) / 2)) ∂μ.prod μ

private noncomputable def crossingTransform (μ : Measure Ω)
    (read : Ω → (W → ℝ)) (f : Ω → ℝ≥0∞)
    (_hread : Measurable read) (_hf : Measurable f) (u : W → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, f x * crossingFeature (read x) u ∂μ

private theorem measurable_crossingTransform {μ : Measure Ω} [SFinite μ]
    {read : Ω → (W → ℝ)} (hread : Measurable read) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (crossingTransform μ read f hread hf) := by
  have ha : Measurable (fun p : (W → ℝ) × Ω => read p.2) := hread.comp measurable_snd
  have hc : Measurable (fun p : (W → ℝ) × Ω => crossingFeature (read p.2) p.1) :=
    measurable_crossingFeature_apply ha measurable_fst
  exact ((hf.comp measurable_snd).mul hc).lintegral_prod_right' (ν := μ)

private theorem gaussianReflectionPair_factor {μ : Measure Ω} [SFinite μ]
    {read : Ω → (W → ℝ)} (hread : Measurable read) {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    gaussianReflectionPair μ read f g hread hf hg =
      ∫⁻ u, crossingTransform μ read f hread hf u * crossingTransform μ read g hread hg u
        ∂(volume : Measure (W → ℝ)) := by
  let ν : Measure (W → ℝ) := volume
  let J (p : Ω × Ω) (u : W → ℝ) :=
    (f p.1 * crossingFeature (read p.1) u) * (g p.2 * crossingFeature (read p.2) u)
  have hm : Measurable (Function.uncurry J) := by
    have h₁ : Measurable (fun p : (Ω × Ω) × (W → ℝ) => read p.1.1) :=
      hread.comp (measurable_fst.comp measurable_fst)
    have h₂ : Measurable (fun p : (Ω × Ω) × (W → ℝ) => read p.1.2) :=
      hread.comp (measurable_snd.comp measurable_fst)
    have ha := measurable_crossingFeature_apply h₁ measurable_snd
    have hb := measurable_crossingFeature_apply h₂ measurable_snd
    exact ((hf.comp (measurable_fst.comp measurable_fst)).mul ha).mul
      ((hg.comp (measurable_snd.comp measurable_fst)).mul hb)
  calc
    _ = ∫⁻ p, ∫⁻ u, J p u ∂ν ∂μ.prod μ := by
      apply lintegral_congr
      intro p
      have hmeas : Measurable (fun u => crossingFeature (read p.1) u *
          crossingFeature (read p.2) u) :=
        (measurable_crossingFeature_apply measurable_const measurable_id).mul
          (measurable_crossingFeature_apply measurable_const measurable_id)
      have hJ (u : W → ℝ) : J p u = (f p.1 * g p.2) *
          (crossingFeature (read p.1) u * crossingFeature (read p.2) u) :=
        mul_mul_mul_comm _ _ _ _
      simp_rw [hJ]
      rw [lintegral_const_mul _ hmeas, lintegral_crossingFeature_mul]
    _ = ∫⁻ u, ∫⁻ p, J p u ∂μ.prod μ ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro u
      have hm' : Measurable (fun x => crossingFeature (read x) u) :=
        measurable_crossingFeature_apply hread measurable_const
      exact lintegral_prod_mul (hf.mul hm').aemeasurable (hg.mul hm').aemeasurable

/-- The extended reflection Cauchy–Schwarz inequality for any two nonnegative
measurable half densities. -/
theorem gaussianReflectionPair_sq_le {μ : Measure Ω} [SFinite μ]
    {read : Ω → (W → ℝ)} (hread : Measurable read) {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    gaussianReflectionPair μ read f g hread hf hg ^ 2 ≤
      gaussianReflectionPair μ read f f hread hf hf * gaussianReflectionPair μ read g g hread hg hg := by
  let ν : Measure (W → ℝ) := volume
  have h₂ : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h₂
    (measurable_crossingTransform (μ := μ) hread hf).aemeasurable
    (measurable_crossingTransform (μ := μ) hread hg).aemeasurable
  have hs := pow_le_pow_left' hc 2
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat] at hs
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast] at hs
  norm_num at hs
  simp only [gaussianReflectionPair_factor hread hf hg, gaussianReflectionPair_factor hread hf hf,
    gaussianReflectionPair_factor hread hg hg]
  simpa only [pow_two] using hs

end CauchySchwarz

end Phi44.Proofs.GaussDom
