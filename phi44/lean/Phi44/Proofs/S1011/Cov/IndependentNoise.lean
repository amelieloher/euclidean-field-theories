module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

/-! Second moments of linear observations with an independent centered noise, as in paper line 3065. -/

namespace Phi44.Proofs

open MeasureTheory

/-- Adding an independent centered noise adds second moments, including mixed moments
between distinct coordinates. -/
public theorem covariance_independent_noise_moment {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F₁ F₂ : X → ℝ} {Z₁ Z₂ : Y → ℝ}
    (hF₁ : Integrable F₁ μ) (hF₂ : Integrable F₂ μ)
    (hZ₁ : Integrable Z₁ ν) (hZ₂ : Integrable Z₂ ν)
    (hF : Integrable (fun x => F₁ x * F₂ x) μ)
    (hZ : Integrable (fun y => Z₁ y * Z₂ y) ν)
    (hz₁ : ∫ y, Z₁ y ∂ν = 0) (hz₂ : ∫ y, Z₂ y ∂ν = 0) :
    Integrable (fun p : X × Y => (F₁ p.1 + Z₁ p.2) * (F₂ p.1 + Z₂ p.2)) (μ.prod ν) ∧
    (∫ p : X × Y, (F₁ p.1 + Z₁ p.2) * (F₂ p.1 + Z₂ p.2) ∂(μ.prod ν)) =
      (∫ x, F₁ x * F₂ x ∂μ) + ∫ y, Z₁ y * Z₂ y ∂ν := by
  let a (p : X × Y) := F₁ p.1 * F₂ p.1
  let b (p : X × Y) := F₁ p.1 * Z₂ p.2
  let c (p : X × Y) := F₂ p.1 * Z₁ p.2
  let d (p : X × Y) := Z₁ p.2 * Z₂ p.2
  have ha : Integrable a (μ.prod ν) := hF.comp_fst ν
  have hb : Integrable b (μ.prod ν) := hF₁.mul_prod hZ₂
  have hc : Integrable c (μ.prod ν) := hF₂.mul_prod hZ₁
  have hd : Integrable d (μ.prod ν) := hZ.comp_snd μ
  have he (p : X × Y) : (F₁ p.1 + Z₁ p.2) * (F₂ p.1 + Z₂ p.2) = (a p + b p + c p) + d p := by
    dsimp only [a, b, c, d]
    ring
  simp_rw [he]
  refine ⟨((ha.add hb).add hc).add hd, ?_⟩
  have hab : (∫ p, a p + b p ∂(μ.prod ν)) = (∫ p, a p ∂(μ.prod ν)) + ∫ p, b p ∂(μ.prod ν) :=
    integral_add ha hb
  have habc : (∫ p, a p + b p + c p ∂(μ.prod ν)) =
      (∫ p, a p + b p ∂(μ.prod ν)) + ∫ p, c p ∂(μ.prod ν) :=
    integral_add (ha.add hb) hc
  have habcd : (∫ p, a p + b p + c p + d p ∂(μ.prod ν)) =
      (∫ p, a p + b p + c p ∂(μ.prod ν)) + ∫ p, d p ∂(μ.prod ν) :=
    integral_add ((ha.add hb).add hc) hd
  rw [habcd, habc, hab]
  simp only [b, c, integral_prod_mul, hz₁, hz₂, mul_zero, add_zero]
  have hfst := integral_fun_fst (μ := μ) (ν := ν) (fun x => F₁ x * F₂ x)
  have hsnd := integral_fun_snd (μ := μ) (ν := ν) (fun y => Z₁ y * Z₂ y)
  simpa only [probReal_univ, one_smul] using congrArg₂ (· + ·) hfst hsnd

end Phi44.Proofs
