module

public import Phi44.Proofs.S1314.Cubic.WeightedAdjoint
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth functions in the weak generator domain

This connects the pointwise Gaussian generator calculation and its
interacting score correction to the weak form in lines 4804–4808.
-/

open Filter MeasureTheory Finset
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The classical derivative of a smooth function is its distributional
gradient when the function and derivatives are square-integrable. -/
public theorem cubic_smooth_weakGrad (μ : Measure (X → ℝ)) (F : (X → ℝ) → ℂ)
    (hF : ContDiff ℝ ∞ F) (hF₂ : MemLp F 2 μ)
    (hG₂ : ∀ i, MemLp (partialAt F i) 2 μ) :
    IsWeakGrad μ F (fun φ i => partialAt F i φ) := by
  refine ⟨hF₂, hG₂, fun ψ hψ hc i => ?_⟩
  let ψc (φ : X → ℝ) : ℂ := ψ φ
  have hψc : ContDiff ℝ ∞ ψc := Complex.ofRealCLM.contDiff.comp hψ
  have hc' : HasCompactSupport ψc := hc.comp_left Complex.ofReal_zero
  have hdiff (φ : X → ℝ) : partialAt ψc i φ = ((partialAt ψ i φ : ℝ) : ℂ) := by
    unfold partialAt ψc
    exact congrArg (fun L : (X → ℝ) →L[ℝ] ℂ => L (Pi.single i 1))
      (Complex.ofRealCLM.hasFDerivAt.comp φ
        (hψ.differentiable (by simp) φ).hasFDerivAt).fderiv
  have hi := ((OneForm.smoothPartial hF i).continuous.mul hψc.continuous).integrable_of_hasCompactSupport
    (μ := volume) hc'.mul_left
  have hi' := (hF.continuous.mul (OneForm.smoothPartial hψc i).continuous).integrable_of_hasCompactSupport
    (μ := volume) (OneForm.compactPartial hc' i).mul_left
  have hab := (hF.continuous.mul hψc.continuous).integrable_of_hasCompactSupport (μ := volume) hc'.mul_left
  have hibp : (∫ z, F z * partialAt ψc i z) = -(∫ z, partialAt F i z * ψc z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hi' hab
      (fun z _ => hF.differentiable (by simp) z) (fun z _ => hψc.differentiable (by simp) z)
  change Integrable (fun φ => F φ * partialAt ψc i φ) volume at hi'
  simp_rw [hdiff] at hi' hibp
  exact ⟨hi', hi, hibp⟩

private theorem cubic_weakGrad_conj {μ : Measure (X → ℝ)}
    {ψ : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (hψ : IsWeakGrad μ ψ G) :
    IsWeakGrad μ (fun φ => conj (ψ φ)) (fun φ i => conj (G φ i)) := by
  refine ⟨hψ.1.star, fun i => (hψ.2.1 i).star, fun v hv hvc i => ?_⟩
  obtain ⟨ha, hb, he⟩ := hψ.2.2 v hv hvc i
  refine ⟨?_, ?_, ?_⟩
  · have hh := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp ha
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      map_mul, Complex.conj_ofReal] using hh
  · have hh := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hb
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      map_mul, Complex.conj_ofReal] using hh
  · have h := congrArg (conj : ℂ → ℂ) he
    simp only [map_neg, ← integral_conj, map_mul, Complex.conj_ofReal] at h
    exact h

private theorem cubic_smooth_generator_pair {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    (f : (X → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hG₂ : ∀ i, MemLp (fun φ => (sitePartial i f φ : ℂ)) 2 (gibbsLaw H))
    (hA₂ : ∀ i, MemLp (fun φ => ((sitePartial i (sitePartial i f) φ -
        sitePartial i H φ * sitePartial i f φ : ℝ) : ℂ)) 2 (gibbsLaw H))
    (ψ : (X → ℝ) → ℂ) (G : (X → ℝ) → X → ℂ)
    (hψ : IsWeakGrad (gibbsLaw H) ψ G) :
    l2InnerField (gibbsLaw H) G (fun φ i => (sitePartial i f φ : ℂ)) =
      -l2Inner (gibbsLaw H) ψ (fun φ => (∑ i, (sitePartial i (sitePartial i f) φ -
        sitePartial i H φ * sitePartial i f φ) : ℝ)) := by
  let μ := gibbsLaw H
  let J (i : X) (φ : X → ℝ) : ℝ :=
    sitePartial i (sitePartial i f) φ - sitePartial i H φ * sitePartial i f φ
  have hcψ := cubic_weakGrad_conj hψ
  have he (i : X) : (∫ φ, conj (G φ i) * (sitePartial i f φ : ℂ) ∂μ) =
      -(∫ φ, conj (ψ φ) * (J i φ : ℂ) ∂μ) := by
    have hi : MemLp (fun φ => ((sitePartial i H φ * sitePartial i f φ -
      sitePartial i (sitePartial i f) φ : ℝ) : ℂ)) 2 μ := by
      have h := (hA₂ i).neg
      change MemLp (fun φ => -((J i φ : ℝ) : ℂ)) 2 μ at h
      simpa only [J, ← Complex.ofReal_neg, neg_sub] using h
    have h := cubic_weighted_adjoint hH hcψ i (sitePartial i f)
      (OneForm.smoothPartial hf i) (hG₂ i) hi
    have hn (φ : X → ℝ) : (sitePartial i H φ * sitePartial i f φ -
      sitePartial i (sitePartial i f) φ : ℝ) = -J i φ := by
      dsimp [J]
      ring
    simp only [hn, Complex.ofReal_neg, mul_neg, integral_neg] at h
    exact h
  have hLeft (i : X) : Integrable (fun φ => conj (G φ i) * (sitePartial i f φ : ℂ)) μ :=
    (hψ.2.1 i).star.integrable_mul (hG₂ i)
  have hRight (i : X) : Integrable (fun φ => conj (ψ φ) * (J i φ : ℂ)) μ :=
    hψ.1.star.integrable_mul (hA₂ i)
  change (∫ φ, ∑ i, conj (G φ i) * (sitePartial i f φ : ℂ) ∂μ) =
    -(∫ φ, conj (ψ φ) * ((∑ i, J i φ) : ℝ) ∂μ)
  simp only [Complex.ofReal_sum, mul_sum]
  rw [integral_finsetSum _ (fun i _ => hLeft i), integral_finsetSum _ (fun i _ => hRight i),
    ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => he i

private theorem cubic_smooth_real_weakGrad (μ : Measure (X → ℝ)) (f : (X → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hF₂ : MemLp (fun φ => (f φ : ℂ)) 2 μ)
    (hG₂ : ∀ i, MemLp (fun φ => (sitePartial i f φ : ℂ)) 2 μ) :
    IsWeakGrad μ (fun φ => (f φ : ℂ)) (fun φ i => (sitePartial i f φ : ℂ)) := by
  let fC (φ : X → ℝ) := (f φ : ℂ)
  have hc : ContDiff ℝ ∞ fC := Complex.ofRealCLM.contDiff.comp hf
  have hg (i : X) (φ : X → ℝ) : partialAt fC i φ = (sitePartial i f φ : ℂ) := by
    unfold partialAt sitePartial fC
    exact congrArg (fun L : (X → ℝ) →L[ℝ] ℂ => L (Pi.single i 1))
      (Complex.ofRealCLM.hasFDerivAt.comp φ (hf.differentiable (by simp) φ).hasFDerivAt).fderiv
  have hmem (i : X) : MemLp (partialAt fC i) 2 μ := by
    rw [funext (hg i)]
    exact hG₂ i
  have he : (fun φ i => partialAt fC i φ) = fun φ i => (sitePartial i f φ : ℂ) :=
    funext fun φ => funext fun i => hg i φ
  rw [← he]
  exact cubic_smooth_weakGrad μ fC hc hF₂ hmem

/-- The weak generator takes the expected Laplacian-minus-drift form
on a smooth real function with square-integrable derivatives and
weighted adjoints. -/
public theorem cubic_smooth_weakGenerator {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    (f : (X → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hF₂ : MemLp (fun φ => (f φ : ℂ)) 2 (gibbsLaw H))
    (hG₂ : ∀ i, MemLp (fun φ => (sitePartial i f φ : ℂ)) 2 (gibbsLaw H))
    (hA₂ : ∀ i, MemLp (fun φ => ((sitePartial i (sitePartial i f) φ -
        sitePartial i H φ * sitePartial i f φ : ℝ) : ℂ)) 2 (gibbsLaw H)) :
    IsWeakGenerator (gibbsLaw H) (fun φ => (f φ : ℂ))
      (fun φ i => (sitePartial i f φ : ℂ))
      (fun φ => (∑ i, (sitePartial i (sitePartial i f) φ -
        sitePartial i H φ * sitePartial i f φ) : ℝ)) := by
  let μ := gibbsLaw H
  let J (i : X) (φ : X → ℝ) : ℝ :=
    sitePartial i (sitePartial i f) φ - sitePartial i H φ * sitePartial i f φ
  have hgmem : MemLp (fun φ => ∑ i, (J i φ : ℂ)) 2 μ :=
    memLp_finsetSum (f := fun i φ => (J i φ : ℂ)) univ fun i _ => hA₂ i
  have hmem : MemLp (fun φ => ((∑ i, J i φ : ℝ) : ℂ)) 2 μ := by
    simp only [Complex.ofReal_sum]
    exact hgmem
  exact ⟨cubic_smooth_real_weakGrad μ f hf hF₂ hG₂, hmem,
    cubic_smooth_generator_pair hH f hf hG₂ hA₂⟩

end Phi44.Proofs
