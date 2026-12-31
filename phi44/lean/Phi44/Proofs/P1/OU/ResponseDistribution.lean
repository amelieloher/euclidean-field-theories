module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S12.OneForm.Smooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Distributional equation for the scalar response

The generator equation of line 4956 gives a distributional equation for
the response multiplied by the Gibbs density. This is the form needed
for the local elliptic regularity invocation in line 4954.
-/

open Filter MeasureTheory
open scoped ContDiff ComplexConjugate

namespace Phi44.Proofs

open OneForm (smoothPartial compactPartial)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem ou_real_partial_cast {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (i : ι) (φ : ι → ℝ) :
    partialAt (fun z => (f z : ℂ)) i φ = ((partialAt f i φ : ℝ) : ℂ) := by
  exact congrArg (fun D : (ι → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp φ (hf φ).hasFDerivAt).fderiv

/-- Smooth compactly supported real tests belong to the complex form domain. -/
public theorem ou_smooth_test_weakGrad {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsWeakGrad μ (fun z => (f z : ℂ)) (fun z i => ((partialAt f i z : ℝ) : ℂ)) := by
  have hcDiff : ContDiff ℝ ∞ (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hcc : HasCompactSupport (fun z => (f z : ℂ)) := hc.comp_left Complex.ofReal_zero
  refine ⟨hcDiff.continuous.memLp_of_hasCompactSupport hcc, fun i => ?_, ?_⟩
  · exact Continuous.memLp_of_hasCompactSupport
      (Complex.continuous_ofReal.comp (smoothPartial hf i).continuous)
      ((compactPartial hc i).comp_left Complex.ofReal_zero)
  intro ψ hψ hψc i
  have hψ' : ContDiff ℝ ∞ (fun z => (ψ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hcψ' : HasCompactSupport (fun z => (ψ z : ℂ)) := hψc.comp_left Complex.ofReal_zero
  have hi : Integrable (fun z => partialAt (fun y => (f y : ℂ)) i z * (ψ z : ℂ)) volume :=
    ((smoothPartial hcDiff i).continuous.mul hψ'.continuous).integrable_of_hasCompactSupport hcψ'.mul_left
  have hi' : Integrable (fun z => (f z : ℂ) * partialAt (fun y => (ψ y : ℂ)) i z) volume :=
    (hcDiff.continuous.mul (smoothPartial hψ' i).continuous).integrable_of_hasCompactSupport
      (compactPartial hcψ' i).mul_left
  have hi₀ : Integrable (fun z => (f z : ℂ) * (ψ z : ℂ)) volume :=
    (Continuous.mul hcDiff.continuous hψ'.continuous).integrable_of_hasCompactSupport hcψ'.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hi' hi₀
    (fun z _ => hcDiff.differentiable (by simp) z)
    (fun z _ => hψ'.differentiable (by simp) z)
  simp_rw [ou_real_partial_cast (hf.differentiable (by simp)) i] at hi
  simp_rw [ou_real_partial_cast (hψ.differentiable (by simp)) i] at hi'
  refine ⟨hi', hi, ?_⟩
  change (∫ z, (f z : ℂ) * partialAt (fun y => (ψ y : ℂ)) i z) =
    -(∫ z, partialAt (fun y => (f y : ℂ)) i z * (ψ z : ℂ)) at he
  simpa only [ou_real_partial_cast (hf.differentiable (by simp)),
    ou_real_partial_cast (hψ.differentiable (by simp))] using he

private theorem ou_density_test_partial {H ψ : (ι → ℝ) → ℝ}
    (hH : Differentiable ℝ H) (hψ : Differentiable ℝ ψ) (i : ι) (z : ι → ℝ) :
    partialAt (fun y => Real.exp (-H y) * ψ y) i z =
      Real.exp (-H z) * (partialAt ψ i z - partialAt H i z * ψ z) := by
  have h := ((((hH z).hasFDerivAt.neg).exp).mul (hψ z).hasFDerivAt).fderiv
  unfold partialAt
  rw [show fderiv ℝ (fun y => Real.exp (-H y) * ψ y) z = _ from h]
  simp only [add_apply, smul_apply, smul_eq_mul,
    neg_apply, Pi.neg_apply]
  ring

omit [DecidableEq ι] in
private theorem ou_tilted_complex_integral {H : (ι → ℝ) → ℝ} {a : (ι → ℝ) → ℂ} :
    (∫ z, a z ∂gibbsLaw H) =
      (((∫ z, Real.exp (-H z))⁻¹ : ℝ) : ℂ) * ∫ z, (Real.exp (-H z) : ℂ) * a z := by
  simp only [gibbsLaw, integral_tilted, div_eq_inv_mul, mul_smul,
    Complex.real_smul, integral_const_mul]

/-- The weak generator equation implies the distributional equation with
drift acting on the test and with the unknown multiplied by the Gibbs
density. The identity is written for real tests. -/
public theorem ou_response_distribution {H ψ : (ι → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {Z : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} {K : (ι → ℝ) → ℂ}
    (hZ : IsWeakGenerator (gibbsLaw H) Z G K) :
    let d := fun z => Real.exp (-H z)
    (∫ z, (d z : ℂ) * Z z * ∑ i, ((partialAt (partialAt ψ i) i z : ℝ) : ℂ)) =
      (∑ i, ∫ z, (d z : ℂ) * Z z * ((partialAt H i z * partialAt ψ i z : ℝ) : ℂ)) +
      ∫ z, (d z : ℂ) * K z * (ψ z : ℂ) := by
  intro d
  let : IsProbabilityMeasure (gibbsLaw H) := isProbabilityMeasure_tilted hd.1
  have hw := (hZ.2.2 _ _ (ou_smooth_test_weakGrad hψ hψc))
  simp only [l2InnerField, l2Inner, Complex.conj_ofReal, ou_tilted_complex_integral,
    ← mul_neg] at hw
  have hh := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hd.2.ne')) hw
  have hds : ContDiff ℝ ∞ d := hH.neg.exp
  have hint (f : (ι → ℝ) → ℂ) (hf : MemLp f 2 (gibbsLaw H))
      (v : (ι → ℝ) → ℝ) (hv : Continuous v) (hc : HasCompactSupport v) :
      Integrable (fun z => (d z : ℂ) * f z * (v z : ℂ)) volume := by
    have hL : MemLp (fun z => (v z : ℂ)) 2 (gibbsLaw H) :=
      (Complex.continuous_ofReal.comp hv).memLp_of_hasCompactSupport
        (hc.comp_left Complex.ofReal_zero)
    have hi : Integrable (fun z => f z * (v z : ℂ)) (gibbsLaw H) :=
      hf.integrable_mul hL
    have ht := (integrable_tilted_iff hd.1 _).mp hi
    exact ht.congr (Eventually.of_forall fun z => by
      change d z • (f z * (v z : ℂ)) = _
      rw [Complex.real_smul]
      exact (mul_assoc _ _ _).symm)
  have hg (i : ι) := hint _ (hZ.1.2.1 i) _ (smoothPartial hψ i).continuous (compactPartial hψc i)
  have hz (i : ι) := hint _ hZ.1.1 _ (smoothPartial (smoothPartial hψ i) i).continuous
    (compactPartial (compactPartial hψc i) i)
  have hb (i : ι) : Integrable
      (fun z => (d z : ℂ) * Z z * ((partialAt H i z * partialAt ψ i z : ℝ) : ℂ)) volume := hint _ hZ.1.1 _ ((smoothPartial hH i).continuous.mul (smoothPartial hψ i).continuous)
    (compactPartial hψc i).mul_left
  have hp (i : ι) :
      (∫ z, (d z : ℂ) * Z z * ((partialAt (partialAt ψ i) i z : ℝ) : ℂ)) =
        (∫ z, (d z : ℂ) * Z z * ((partialAt H i z * partialAt ψ i z : ℝ) : ℂ)) -
        ∫ z, (d z : ℂ) * G z i * ((partialAt ψ i z : ℝ) : ℂ) := by
    have hdist := (hZ.1.2.2 (fun z => d z * partialAt ψ i z)
      (hds.mul (smoothPartial hψ i)) (compactPartial hψc i).mul_left i).2.2
    have hleft (z : ι → ℝ) :
        Z z * ((partialAt (fun y => d y * partialAt ψ i y) i z : ℝ) : ℂ) =
          (d z : ℂ) * Z z * ((partialAt (partialAt ψ i) i z : ℝ) : ℂ) -
          (d z : ℂ) * Z z * ((partialAt H i z * partialAt ψ i z : ℝ) : ℂ) := by
      rw [ou_density_test_partial (hH.differentiable (by simp))
        ((smoothPartial hψ i).differentiable (by simp)), Complex.ofReal_mul, Complex.ofReal_sub]
      ring
    rw [show (fun z => Z z * ((partialAt (fun y => d y * partialAt ψ i y) i z : ℝ) : ℂ)) =
      _ from funext hleft, integral_sub (hz i) (hb i)] at hdist
    have hrhs : (fun z => G z i * ((d z * partialAt ψ i z : ℝ) : ℂ)) =
        fun z => (d z : ℂ) * G z i * (partialAt ψ i z : ℝ) := by
      funext z
      rw [Complex.ofReal_mul]
      ring
    rw [hrhs] at hdist
    linear_combination hdist
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hz i)]
  simp_rw [hp]
  rw [Finset.sum_sub_distrib]
  have hterm (i : ι) (z : ι → ℝ) :
      (d z : ℂ) * (((partialAt ψ i z : ℝ) : ℂ) * G z i) =
        (d z : ℂ) * G z i * ((partialAt ψ i z : ℝ) : ℂ) := by ring
  change (∫ z, (d z : ℂ) * ∑ i, ((partialAt ψ i z : ℝ) : ℂ) * G z i) =
    -(∫ z, (d z : ℂ) * ((ψ z : ℂ) * K z)) at hh
  simp_rw [Finset.mul_sum, hterm] at hh
  rw [integral_finsetSum _ (fun i _ => hg i)] at hh
  simp_rw [show ∀ z, (d z : ℂ) * ((ψ z : ℂ) * K z) = (d z : ℂ) * K z * (ψ z : ℂ)
    from fun z => by ring] at hh
  rw [hh, sub_neg_eq_add]

end Phi44.Proofs
