module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.P1.OU.ResponseSmooth
import Phi44.Proofs.P1.OU.ResponseDistribution
import Phi44.Proofs.S12.OneForm.Smooth
import Phi44.Proofs.S12.OneForm.Quartic
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The scalar response equation in classical form

The classical generator of the smooth response agrees with the weak
generator. This permits using the generator term of paper line 4956 in
the finite-dimensional Itô formula at line 4995.
-/

open Filter MeasureTheory
open scoped ContDiff ComplexConjugate

namespace Phi44.Proofs

open OneForm (smoothPartial compactPartial)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem ou_weighted_classical_ibp {H ψ : (ι → ℝ) → ℝ} {a : (ι → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (ha : ContDiff ℝ ∞ a) (i : ι) :
    let d := fun z => Real.exp (-H z)
    (∫ z, (d z : ℂ) * (((partialAt ψ i z : ℝ) : ℂ) * a z)) =
      -(∫ z, (ψ z : ℂ) * ((d z : ℂ) * (partialAt a i z - (partialAt H i z : ℝ) * a z))) := by
  intro d
  let v := fun z => (d z : ℂ) * a z
  let test := fun z => (ψ z : ℂ)
  have hv : ContDiff ℝ ∞ v := (Complex.ofRealCLM.contDiff.comp hH.neg.exp).mul ha
  have ht : ContDiff ℝ ∞ test := Complex.ofRealCLM.contDiff.comp hψ
  have htc : HasCompactSupport test := hcψ.comp_left Complex.ofReal_zero
  have h1 : Integrable (fun z => partialAt v i z * test z) volume :=
    ((smoothPartial hv i).continuous.mul ht.continuous).integrable_of_hasCompactSupport htc.mul_left
  have h2 : Integrable (fun z => v z * partialAt test i z) volume :=
    (hv.continuous.mul (smoothPartial ht i).continuous).integrable_of_hasCompactSupport
      (compactPartial htc i).mul_left
  have h3 : Integrable (fun z => v z * test z) volume :=
    (hv.continuous.mul ht.continuous).integrable_of_hasCompactSupport htc.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun z _ => hv.differentiable (by simp) z) (fun z _ => ht.differentiable (by simp) z)
  have ht' (z : ι → ℝ) : partialAt test i z = ((partialAt ψ i z : ℝ) : ℂ) :=
    congrArg (fun D : (ι → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
      (Complex.ofRealCLM.hasFDerivAt.comp z ((hψ.differentiable (by simp) z).hasFDerivAt)).fderiv
  have hv' (z : ι → ℝ) :
      partialAt v i z = (d z : ℂ) * (partialAt a i z - (partialAt H i z : ℝ) * a z) := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp z
      (((hH.differentiable (by simp) z).hasFDerivAt.neg).exp)).mul
      ((ha.differentiable (by simp) z).hasFDerivAt)).fderiv
    unfold partialAt
    rw [show fderiv ℝ v z = _ from h]
    simp only [add_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply,
      neg_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, d, Function.comp_apply]
    ring
  change (∫ z, v z * partialAt test i z) = -(∫ z, partialAt v i z * test z) at he
  simp_rw [ht', hv'] at he
  simpa only [v, test, mul_assoc, mul_comm (((partialAt ψ i _ : ℝ) : ℂ)) (a _),
    mul_comm ((d _ : ℂ) * _) (↑(ψ _))] using he

/-- Identification of the weak generator with the pointwise differential
expression, when the weak generator has a continuous representative. -/
public theorem ou_smooth_rep_generator {H : (ι → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {Z F K K₀ : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ}
    (h : IsWeakGenerator (gibbsLaw H) Z G K) (hF : ContDiff ℝ ∞ F)
    (hZF : Z =ᵐ[gibbsLaw H] F) (hK : Continuous K₀) (hKK : K =ᵐ[gibbsLaw H] K₀) :
    ∀ z, (∑ i, (partialAt (partialAt F i) i z - (partialAt H i z : ℝ) * partialAt F i z)) = K₀ z := by
  let d := fun z => Real.exp (-H z)
  let LF := fun z => ∑ i, (partialAt (partialAt F i) i z -
    (partialAt H i z : ℝ) * partialAt F i z)
  have hdC : Continuous (fun z => (d z : ℂ)) := Complex.continuous_ofReal.comp hH.continuous.neg.rexp
  have hLF : Continuous LF := continuous_finsetSum _ fun i _ =>
    (smoothPartial (smoothPartial hF i) i).continuous.sub
      ((Complex.continuous_ofReal.comp (smoothPartial hH i).continuous).mul (smoothPartial hF i).continuous)
  have hvol : (volume : Measure (ι → ℝ)) ≪ gibbsLaw H := absolutelyContinuous_tilted hd.1
  have hG (i : ι) : (fun z => G z i) =ᵐ[volume] partialAt F i :=
    hvol.ae_le (ou_smooth_rep_gradient hH.continuous hd h.1 hF hZF i)
  have hEq : (fun z => (d z : ℂ) * LF z) =ᵐ[volume] fun z => (d z : ℂ) * K₀ z := by
    apply ae_eq_of_integral_contDiff_smul_eq (hdC.mul hLF).locallyIntegrable (hdC.mul hK).locallyIntegrable
    intro ψ hψ hψc
    let : IsProbabilityMeasure (gibbsLaw H) := isProbabilityMeasure_tilted hd.1
    have hw := h.2.2 _ _ (ou_smooth_test_weakGrad hψ hψc)
    have htilt (f : (ι → ℝ) → ℂ) :
        (∫ z, f z ∂gibbsLaw H) =
          (((∫ z, d z)⁻¹ : ℝ) : ℂ) * ∫ z, (d z : ℂ) * f z := by
      simp only [gibbsLaw, integral_tilted, div_eq_inv_mul, mul_smul, Complex.real_smul, integral_const_mul, d]
    simp only [l2InnerField, l2Inner, Complex.conj_ofReal, htilt, ← mul_neg] at hw
    have hh := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hd.2.ne')) hw
    have hk : K =ᵐ[volume] K₀ := hvol.ae_le hKK
    have he (z : ι → ℝ) (hz : ∀ i, G z i = partialAt F i z) :
        (d z : ℂ) * (∑ i, ((partialAt ψ i z : ℝ) : ℂ) * G z i) =
          ∑ i, (d z : ℂ) * (((partialAt ψ i z : ℝ) : ℂ) * partialAt F i z) := by
      simp only [hz, Finset.mul_sum]
    have hleft := integral_congr_ae ((eventually_all.mpr hG).mono he)
    have hright : (∫ z, (d z : ℂ) * ((ψ z : ℂ) * K z)) =
        ∫ z, (ψ z : ℂ) * ((d z : ℂ) * K₀ z) := by
      apply integral_congr_ae
      filter_upwards [hk] with z hz
      rw [hz, mul_left_comm]
    have lhs (i : ι) : Integrable
        (fun z => (d z : ℂ) * (((partialAt ψ i z : ℝ) : ℂ) * partialAt F i z)) volume :=
      (hdC.mul ((Complex.continuous_ofReal.comp (smoothPartial hψ i).continuous).mul
        (smoothPartial hF i).continuous)).integrable_of_hasCompactSupport
          (((compactPartial hψc i).comp_left Complex.ofReal_zero).mul_right).mul_left
    have rhs (i : ι) : Integrable (fun z => (ψ z : ℂ) * ((d z : ℂ) *
        (partialAt (partialAt F i) i z - (partialAt H i z : ℝ) * partialAt F i z))) volume :=
      ((Complex.continuous_ofReal.comp hψ.continuous).mul (hdC.mul
        ((smoothPartial (smoothPartial hF i) i).continuous.sub
          ((Complex.continuous_ofReal.comp (smoothPartial hH i).continuous).mul
            (smoothPartial hF i).continuous)))).integrable_of_hasCompactSupport
              ((hψc.comp_left Complex.ofReal_zero).mul_right)
    rw [hleft, hright, integral_finsetSum _ (fun i _ => lhs i)] at hh
    have hibp (i : ι) :
        (∫ z, (d z : ℂ) * (((partialAt ψ i z : ℝ) : ℂ) * partialAt F i z)) =
          -(∫ z, (ψ z : ℂ) * ((d z : ℂ) *
            (partialAt (partialAt F i) i z - (partialAt H i z : ℝ) * partialAt F i z))) :=
      ou_weighted_classical_ibp hH hψ hψc (smoothPartial hF i) i
    change (∑ i, ∫ z, (d z : ℂ) * (((partialAt ψ i z : ℝ) : ℂ) * partialAt F i z)) = _ at hh
    simp_rw [hibp] at hh
    rw [Finset.sum_neg_distrib] at hh
    rw [← integral_finsetSum _ (fun i _ => rhs i)] at hh
    simpa only [Complex.real_smul, LF, Pi.mul_apply, Finset.mul_sum] using neg_injective hh
  have he := Measure.eq_of_ae_eq hEq (hdC.mul hLF) (hdC.mul hK)
  intro z
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (congrFun he z)

/-- The responses used in the slow observable have smooth representatives,
with the gradient and the classical generator specified in Theorem D. -/
public theorem ou_torus_response_classical
    (he : ResponseFamily.ExistsUnique.Stmt) (hi : ResponseIdentities.Stmt)
    {L : ℕ} [NeZero L] (mass g : ℝ) (hg : 0 < g) (j : TorusSite L)
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hZ : IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) A Z G)
    (r : ℝ) (hr : 0 < r) :
    let μ := torusGibbs L mass g
    let H := gibbsEnergy L mass g
    let n := (sqNorm μ (wave j)).toReal
    let α := responseCoeff μ (wave j) (Z r)
    ∃ F : TorusField L → ℂ, ContDiff ℝ ∞ F ∧ Z r =ᵐ[μ] F ∧
      (∀ i, (fun z => G r z i) =ᵐ[μ] partialAt F i) ∧
      ∀ z, (∑ i, (partialAt (partialAt F i) i z - (partialAt H i z : ℝ) * partialAt F i z)) =
        -(n⁻¹ : ℝ) * wave j z + ((r ^ 2)⁻¹ : ℝ) * (F z - (α : ℂ) * wave j z) := by
  intro μ H n α
  have hH := OneForm.smoothGibbsEnergy (L := L) mass g
  have hd : HasGibbsDensity H := (hasGibbsDensity_iff_integrable H).mpr
    (firstObservationPosterior L mass g hg).1
  have hX : ContDiff ℝ ∞ (wave j) := by
    unfold wave
    refine ContDiff.sum fun x _ => contDiff_const.mul ?_
    have hproj : ContDiff ℝ ∞ (fun z : TorusField L => z x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite L => ℝ) x).contDiff
    exact Complex.ofRealCLM.contDiff.comp hproj
  obtain ⟨F, hF, hFZ, hFG⟩ :=
    ou_response_smooth hH hd hX (he L mass g hg j).1 (hZ r hr)
  refine ⟨F, hF, hFZ, hFG, ?_⟩
  have hgen := (hi L mass g hg j A Z G hZ r hr).2.2.2.2.2
  apply ou_smooth_rep_generator hH hd hgen hF hFZ
  · exact ((contDiff_const.mul hX).add
      (contDiff_const.mul (hF.sub (contDiff_const.mul hX)))).continuous
  · filter_upwards [hFZ] with z hz
    change -((n : ℂ)⁻¹ * wave j z - ((r : ℂ) ^ 2)⁻¹ * (Z r z - (α : ℂ) * wave j z)) = _
    rw [hz]
    push_cast
    ring

end Phi44.Proofs
