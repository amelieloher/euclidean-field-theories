module

public import Phi44.Statements.S12.SecondDerivativeLocality
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S7b.HsInv.EllipticRegularity
import Phi44.Proofs.S12.OneForm.Cutoff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S12.OneForm.Quartic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.LinearCombination

/-!
# Smooth response representatives for Lemma 12.5

The distributional argument is adapted from the weak-response proofs in
`Phi44/Proofs/P1/OU`, using the elliptic regularity theorem of Section 7b.
The response equation at paper line 360 is identified with a pointwise equation
on the smooth representative before taking the derivatives in line 4191.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate

namespace Phi44.Proofs

open OneForm (smoothPartial compactPartial)
open HsRegularity

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem locality_real_partial_cast {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (i : ι) (φ : ι → ℝ) :
    partialAt (fun z => (f z : ℂ)) i φ = ((partialAt f i φ : ℝ) : ℂ) := by
  exact congrArg (fun D : (ι → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp φ (hf φ).hasFDerivAt).fderiv

/-- Smooth compactly supported real tests belong to the complex form domain. -/
private theorem locality_smooth_test_weakGrad {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsWeakGrad μ (fun z => (f z : ℂ)) (fun z i => ((partialAt f i z : ℝ) : ℂ)) := by
  have hcDiff : ContDiff ℝ ∞ (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hcc : HasCompactSupport (fun z => (f z : ℂ)) := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  refine ⟨hcDiff.continuous.memLp_of_hasCompactSupport hcc, fun i => ?_, ?_⟩
  · exact Continuous.memLp_of_hasCompactSupport
      (Complex.continuous_ofReal.comp (smoothPartial hf i).continuous)
      ((compactPartial hc i).comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  intro ψ hψ hψc i
  have hψ' : ContDiff ℝ ∞ (fun z => (ψ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hcψ' : HasCompactSupport (fun z => (ψ z : ℂ)) := hψc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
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
  simp_rw [locality_real_partial_cast (hf.differentiable (by simp)) i] at hi
  simp_rw [locality_real_partial_cast (hψ.differentiable (by simp)) i] at hi'
  refine ⟨hi', hi, ?_⟩
  change (∫ z, (f z : ℂ) * partialAt (fun y => (ψ y : ℂ)) i z) =
    -(∫ z, partialAt (fun y => (f y : ℂ)) i z * (ψ z : ℂ)) at he
  simpa only [locality_real_partial_cast (hf.differentiable (by simp)),
    locality_real_partial_cast (hψ.differentiable (by simp))] using he

public theorem locality_density_test_partial {H ψ : (ι → ℝ) → ℝ}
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
private theorem locality_tilted_complex_integral {H : (ι → ℝ) → ℝ} {a : (ι → ℝ) → ℂ} :
    (∫ z, a z ∂gibbsLaw H) =
      (((∫ z, Real.exp (-H z))⁻¹ : ℝ) : ℂ) * ∫ z, (Real.exp (-H z) : ℂ) * a z := by
  simp only [gibbsLaw, integral_tilted, div_eq_inv_mul, mul_smul,
    Complex.real_smul, integral_const_mul]

/-- The weak generator equation implies the distributional equation with
drift acting on the test and with the unknown multiplied by the Gibbs
density. The identity is written for real tests. -/
private theorem locality_response_distribution {H ψ : (ι → ℝ) → ℝ}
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
  have hw := (hZ.2.2 _ _ (locality_smooth_test_weakGrad hψ hψc))
  simp only [l2InnerField, l2Inner, Complex.conj_ofReal, locality_tilted_complex_integral,
    ← mul_neg] at hw
  have hh := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hd.2.ne')) hw
  have hds : ContDiff ℝ ∞ d := hH.neg.exp
  have hint (f : (ι → ℝ) → ℂ) (hf : MemLp f 2 (gibbsLaw H))
      (v : (ι → ℝ) → ℝ) (hv : Continuous v) (hc : HasCompactSupport v) :
      Integrable (fun z => (d z : ℂ) * f z * (v z : ℂ)) volume := by
    have hL : MemLp (fun z => (v z : ℂ)) 2 (gibbsLaw H) :=
      (Complex.continuous_ofReal.comp hv).memLp_of_hasCompactSupport
        (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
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
      rw [locality_density_test_partial (hH.differentiable (by simp))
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


omit [DecidableEq ι] in
private theorem locality_local_memLp {H : (ι → ℝ) → ℝ}
    (hH : Continuous H) (hd : HasGibbsDensity H)
    {Z : (ι → ℝ) → ℂ} (hZ : MemLp Z 2 (gibbsLaw H))
    {K : Set (ι → ℝ)} (hK : IsCompact K) : MemLp Z 2 (volume.restrict K) := by
  apply (memLp_indicator_iff_restrict hK.measurableSet).mp
  apply OneForm.gibbsMemLpCompact hH hd (hZ.indicator hK.measurableSet)
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal Set.support_indicator_subset hK.isClosed)

omit [DecidableEq ι] in
private theorem locality_weight_local_memLp {H : (ι → ℝ) → ℝ}
    (hH : Continuous H) (hd : HasGibbsDensity H)
    {Z : (ι → ℝ) → ℂ} (hZ : MemLp Z 2 (gibbsLaw H))
    {K : Set (ι → ℝ)} (hK : IsCompact K) :
    MemLp (fun z => (Real.exp (-H z) : ℂ) * Z z) 2 (volume.restrict K) := by
  have hc : Continuous (fun z => (Real.exp (-H z) : ℂ)) :=
    Complex.continuous_ofReal.comp hH.neg.rexp
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.fun_mul (p := ∞) (memLp_top_of_bound hc.aestronglyMeasurable B
    (ae_restrict_of_forall_mem hK.measurableSet hB)) (locality_local_memLp hH hd hZ hK)

private theorem locality_distribution_complex {H : (ι → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {Z : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} {K : (ι → ℝ) → ℂ}
    (hZ : IsWeakGenerator (gibbsLaw H) Z G K)
    {ψ : (ι → ℝ) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    let U := fun z => (Real.exp (-H z) : ℂ) * Z z
    let V := fun z => (Real.exp (-H z) : ℂ) * K z
    (∫ z, U z * ∑ i, partialAt (partialAt ψ i) i z) =
      (∑ i, ∫ z, U z * ((partialAt H i z : ℝ) * partialAt ψ i z)) +
      ∫ z, V z * ψ z := by
  intro U V
  let ψr := fun z => (ψ z).re
  let ψi := fun z => (ψ z).im
  have hr : ContDiff ℝ ∞ ψr := Complex.reCLM.contDiff.comp hψ
  have hi : ContDiff ℝ ∞ ψi := Complex.imCLM.contDiff.comp hψ
  have hcr : HasCompactSupport ψr := hcψ.comp_left (g := Complex.re) Complex.zero_re
  have hci : HasCompactSupport ψi := hcψ.comp_left (g := Complex.im) Complex.zero_im
  have hU : LocallyIntegrable U volume :=
    locallyIntegrable_iff.mpr fun K₀ hK₀ => by
      let : IsFiniteMeasure (volume.restrict K₀) := isFiniteMeasure_restrict.mpr hK₀.measure_lt_top.ne
      exact (locality_weight_local_memLp hH.continuous hd hZ.1.1 hK₀).integrable (by norm_num)
  have hV : LocallyIntegrable V volume :=
    locallyIntegrable_iff.mpr fun K₀ hK₀ => by
      let : IsFiniteMeasure (volume.restrict K₀) := isFiniteMeasure_restrict.mpr hK₀.measure_lt_top.ne
      exact (locality_weight_local_memLp hH.continuous hd hZ.2.1 hK₀).integrable (by norm_num)
  have htest {f v : (ι → ℝ) → ℂ} (hf : LocallyIntegrable f volume)
      (hv : Continuous v) (hvc : HasCompactSupport v) : Integrable (fun z => f z * v z) volume :=
    hf.integrable_smul_left_of_hasCompactSupport hv hvc |>.congr
      (Eventually.of_forall fun z => mul_comm _ _)
  have part (T : ℂ →L[ℝ] ℝ) {v : (ι → ℝ) → ℂ} (hv : Differentiable ℝ v)
      (i : ι) (z : ι → ℝ) : partialAt (fun z => T (v z)) i z = T (partialAt v i z) := by
    exact congrArg (fun D : (ι → ℝ) →L[ℝ] ℝ => D (Pi.single i 1))
      (T.hasFDerivAt.comp z (hv z).hasFDerivAt).fderiv
  have hsplit (z : ι → ℝ) : ψ z = (ψr z : ℂ) + Complex.I * (ψi z : ℂ) := by
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (ψ z)).symm
  have hp (i : ι) (z : ι → ℝ) :
      partialAt ψ i z = ((partialAt ψr i z : ℝ) : ℂ) + Complex.I * ((partialAt ψi i z : ℝ) : ℂ) := by
    rw [show partialAt ψr i z = (partialAt ψ i z).re from part Complex.reCLM (hψ.differentiable (by simp)) i z,
      show partialAt ψi i z = (partialAt ψ i z).im from part Complex.imCLM (hψ.differentiable (by simp)) i z,
      mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hpp (i : ι) (z : ι → ℝ) :
      partialAt (partialAt ψ i) i z =
        ((partialAt (partialAt ψr i) i z : ℝ) : ℂ) +
          Complex.I * ((partialAt (partialAt ψi i) i z : ℝ) : ℂ) := by
    have hr' : partialAt ψr i = fun z => (partialAt ψ i z).re :=
      funext (part Complex.reCLM (hψ.differentiable (by simp)) i)
    have hi' : partialAt ψi i = fun z => (partialAt ψ i z).im :=
      funext (part Complex.imCLM (hψ.differentiable (by simp)) i)
    rw [hr', hi']
    rw [show partialAt (fun z => (partialAt ψ i z).re) i z =
        (partialAt (partialAt ψ i) i z).re from part Complex.reCLM ((smoothPartial hψ i).differentiable (by simp)) i z,
      show partialAt (fun z => (partialAt ψ i z).im) i z =
        (partialAt (partialAt ψ i) i z).im from part Complex.imCLM ((smoothPartial hψ i).differentiable (by simp)) i z,
      mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hcombine {f : (ι → ℝ) → ℂ} (hf : LocallyIntegrable f volume)
      {a b : (ι → ℝ) → ℂ} (ha : Continuous a) (hb : Continuous b)
      (hca : HasCompactSupport a) (hcb : HasCompactSupport b) :
      (∫ z, f z * (a z + Complex.I * b z)) =
        (∫ z, f z * a z) + Complex.I * ∫ z, f z * b z := by
    simp_rw [mul_add, mul_left_comm (f _) Complex.I]
    rw [integral_add (htest hf ha hca) ((htest hf hb hcb).const_mul _), integral_const_mul]
  have hΔ (v : (ι → ℝ) → ℝ) (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) :
      Continuous (fun z => ∑ i, ((partialAt (partialAt v i) i z : ℝ) : ℂ)) ∧
        HasCompactSupport (fun z => ∑ i, ((partialAt (partialAt v i) i z : ℝ) : ℂ)) := by
    refine ⟨continuous_finsetSum _ fun i _ =>
      Complex.continuous_ofReal.comp (smoothPartial (smoothPartial hv i) i).continuous, ?_⟩
    classical
    have hs (J : Finset ι) : HasCompactSupport
        (fun z => ∑ i ∈ J, ((partialAt (partialAt v i) i z : ℝ) : ℂ)) := by
      induction J using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (HasCompactSupport.zero : HasCompactSupport (0 : (ι → ℝ) → ℂ))
      | insert i J hJ hInd =>
        simp only [Finset.sum_insert hJ]
        exact ((compactPartial (compactPartial hcv i) i).comp_left (g := Complex.ofReal) Complex.ofReal_zero).add hInd
    exact hs Finset.univ
  have hB (v : (ι → ℝ) → ℝ) (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) (i : ι) :
      Continuous (fun z => ((partialAt H i z * partialAt v i z : ℝ) : ℂ)) ∧
        HasCompactSupport (fun z => ((partialAt H i z * partialAt v i z : ℝ) : ℂ)) :=
    ⟨Complex.continuous_ofReal.comp ((smoothPartial hH i).continuous.mul (smoothPartial hv i).continuous),
     ((compactPartial hcv i).mul_left (f := partialAt H i)).comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩
  have hL (z : ι → ℝ) : (∑ i, partialAt (partialAt ψ i) i z) =
      (∑ i, ((partialAt (partialAt ψr i) i z : ℝ) : ℂ)) +
        Complex.I * ∑ i, ((partialAt (partialAt ψi i) i z : ℝ) : ℂ) := by
    simp only [hpp, Finset.sum_add_distrib, Finset.mul_sum]
  have hR (i : ι) (z : ι → ℝ) : (partialAt H i z : ℝ) * partialAt ψ i z =
      ((partialAt H i z * partialAt ψr i z : ℝ) : ℂ) +
        Complex.I * ((partialAt H i z * partialAt ψi i z : ℝ) : ℂ) := by
    rw [hp, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  simp_rw [hL, hR, hsplit]
  rw [hcombine hU (hΔ _ hr hcr).1 (hΔ _ hi hci).1 (hΔ _ hr hcr).2 (hΔ _ hi hci).2,
    hcombine (a := fun z => (ψr z : ℂ)) (b := fun z => (ψi z : ℂ)) hV (Complex.continuous_ofReal.comp hr.continuous)
      (Complex.continuous_ofReal.comp hi.continuous) (hcr.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
      (hci.comp_left (g := Complex.ofReal) Complex.ofReal_zero)]
  simp_rw [fun i => hcombine hU (hB _ hr hcr i).1 (hB _ hi hci i).1
    (hB _ hr hcr i).2 (hB _ hi hci i).2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have er := locality_response_distribution hH hd hr hcr hZ
  have ei := locality_response_distribution hH hd hi hci hZ
  change (∫ z, U z * ∑ i, ((partialAt (partialAt ψr i) i z : ℝ) : ℂ)) = _ at er
  change (∫ z, U z * ∑ i, ((partialAt (partialAt ψi i) i z : ℝ) : ℂ)) = _ at ei
  rw [er, ei]
  ring

private theorem locality_euc_partial {ψ : (ι → ℝ) → ℂ}
    (i : ι) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y => ψ (EuclideanSpace.equiv ι ℝ y)) x (EuclideanSpace.basisFun ι ℝ i) =
      partialAt ψ i (EuclideanSpace.equiv ι ℝ x) := by
  let T := EuclideanSpace.equiv ι ℝ
  change fderiv ℝ (ψ ∘ T) x _ = _
  rw [T.comp_right_fderiv, EuclideanSpace.basisFun_apply]
  rfl

/-- A weak response with smooth forcing has a smooth Gibbs-a.e. representative.
The zero-order term is written as `s Z` to match the resolvent equation. -/
private theorem locality_weak_response_smooth {H : (ι → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {Z X : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} (s : ℝ)
    (hX : ContDiff ℝ ∞ X) (hXL : MemLp X 2 (gibbsLaw H))
    (hZ : IsWeakGenerator (gibbsLaw H) Z G (fun z => (s : ℂ) * Z z - X z)) :
    ∃ F : (ι → ℝ) → ℂ, ContDiff ℝ ∞ F ∧ Z =ᵐ[gibbsLaw H] F := by
  let T := EuclideanSpace.equiv ι ℝ
  let d := fun z => Real.exp (-H z)
  let U := fun z => (d z : ℂ) * Z z
  let u := fun (_ : Unit) x => U (T x)
  let b := fun i x => ((partialAt H i (T x) : ℝ) : ℂ)
  let S := fun (_ : Unit) x => (d (T x) : ℂ) * X (T x)
  let c := fun (_ _ : Unit) (_ : EuclideanSpace ℝ ι) => (s : ℂ)
  have hT : MeasurePreserving T volume volume := PiLp.volume_preserving_ofLp ι
  have intT (v : (ι → ℝ) → ℂ) : (∫ x, v (T x)) = ∫ z, v z :=
    hT.integral_comp T.toHomeomorph.measurableEmbedding v
  have hu (j : Unit) (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) :
      MemLp (u j) 2 (volume.restrict K) := by
    have hC := hK.image T.continuous
    have hL : MemLp ((T '' K).indicator U) 2 volume :=
      (memLp_indicator_iff_restrict hC.measurableSet).mpr
        (locality_weight_local_memLp hH.continuous hd hZ.1.1 hC)
    refine MemLp.ae_eq ?_ ((hL.comp_measurePreserving hT).restrict K)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact Set.indicator_of_mem (Set.mem_image_of_mem T hx) _
  have hs : IsVeryWeakSolution (EuclideanSpace.basisFun ι ℝ) b c S u := by
    intro j ψ hψ hcψ
    let ψ' := fun z => ψ (T.symm z)
    have hψ' : ContDiff ℝ ∞ ψ' := hψ.comp T.symm.contDiff
    have hcψ' : HasCompactSupport ψ' := hcψ.comp_homeomorph T.symm.toHomeomorph
    have he (x : EuclideanSpace ℝ ι) : ψ x = ψ' (T x) :=
      congrArg ψ (T.symm_apply_apply x).symm
    have h₁ (i : ι) (x : EuclideanSpace ℝ ι) :
        fderiv ℝ ψ x (EuclideanSpace.basisFun ι ℝ i) = partialAt ψ' i (T x) := by
      conv_lhs => rw [funext he]
      exact locality_euc_partial i x
    have h₂ (i : ι) (x : EuclideanSpace ℝ ι) :
        fderiv ℝ (fun y => partialAt ψ' i (T y)) x (EuclideanSpace.basisFun ι ℝ i) =
          partialAt (partialAt ψ' i) i (T x) := locality_euc_partial i x
    simp only [u, b, c, S, h₁, h₂, Fintype.sum_unique]
    conv_lhs => rw [intT (fun z => U z * ∑ i, partialAt (partialAt ψ' i) i z)]
    have hdrift (i : ι) : (∫ x, U (T x) * ((partialAt H i (T x) : ℝ) * partialAt ψ' i (T x))) =
        ∫ z, U z * ((partialAt H i z : ℝ) * partialAt ψ' i z) :=
      intT (fun z => U z * ((partialAt H i z : ℝ) * partialAt ψ' i z))
    simp_rw [he]
    rw [show (∑ i, ∫ x, U (T x) * ((partialAt H i (T x) : ℝ) * partialAt ψ' i (T x))) =
      ∑ i, ∫ z, U z * ((partialAt H i z : ℝ) * partialAt ψ' i z) from
        Finset.sum_congr rfl fun i _ => hdrift i]
    rw [intT (fun z => (s : ℂ) * U z * ψ' z), intT (fun z => (d z : ℂ) * X z * ψ' z)]
    have hD := locality_distribution_complex hH hd hZ hψ' hcψ'
    change _ = _ + (∫ z, (d z : ℂ) * ((s : ℂ) * Z z - X z) * ψ' z) at hD
    rw [hD]
    have hv {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 (gibbsLaw H)) :
        Integrable (fun z => (d z : ℂ) * f z * ψ' z) volume := by
      have hh : LocallyIntegrable (fun z => (d z : ℂ) * f z) volume :=
        locallyIntegrable_iff.mpr fun K hK => by
          let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
          exact (locality_weight_local_memLp hH.continuous hd hf hK).integrable (by norm_num)
      exact (hh.integrable_smul_left_of_hasCompactSupport hψ'.continuous hcψ').congr
        (Eventually.of_forall fun z => mul_comm _ _)
    have heq (z : ι → ℝ) :
        (d z : ℂ) * ((s : ℂ) * Z z - X z) * ψ' z =
          ((s : ℂ) * U z * ψ' z) - ((d z : ℂ) * X z * ψ' z) := by
      dsimp only [U]
      ring
    simp_rw [heq]
    have hint : Integrable (fun z => (s : ℂ) * U z * ψ' z) volume := by
      simpa only [U, mul_assoc] using (hv hZ.1.1).const_mul (s : ℂ)
    rw [integral_sub hint (hv hXL)]
    exact (add_sub_assoc _ _ _).symm
  have hdSmooth : ContDiff ℝ ∞ d := hH.neg.exp
  obtain ⟨F, hF, hUF⟩ := exists_smooth_of_isVeryWeakSolution
    (fun i => (Complex.ofRealCLM.contDiff.comp (smoothPartial hH i)).comp T.contDiff)
    (fun _ _ => contDiff_const)
    (fun _ => ((Complex.ofRealCLM.contDiff.comp hdSmooth).mul hX).comp T.contDiff) hu hs ()
  have hdInv : ContDiff ℝ ∞ (fun z => ((d z)⁻¹ : ℝ)) :=
    hdSmooth.inv (fun z => (Real.exp_pos _).ne')
  refine ⟨fun z => F (T.symm z) / (d z : ℂ), ?_, ?_⟩
  · simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
    exact (hF.comp T.symm.contDiff).mul (Complex.ofRealCLM.contDiff.comp hdInv)
  apply (tilted_absolutelyContinuous _ _).ae_le
  have hTs : MeasurePreserving T.symm volume volume := PiLp.volume_preserving_toLp ι
  filter_upwards [hTs.quasiMeasurePreserving.ae_eq_comp hUF] with z hz
  change U (T (T.symm z)) = F (T.symm z) at hz
  rw [T.apply_symm_apply] at hz
  rw [← hz]
  change Z z = ((d z : ℂ) * Z z) / (d z : ℂ)
  rw [mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

/-- The classical gradient of a smooth representative is the weak gradient,
in the same Gibbs law as the response equation. -/
private theorem locality_smooth_rep_gradient {H : (ι → ℝ) → ℝ}
    (hH : Continuous H) (hd : HasGibbsDensity H)
    {Z F : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ}
    (hZ : IsWeakGrad (gibbsLaw H) Z G)
    (hF : ContDiff ℝ ∞ F) (hZF : Z =ᵐ[gibbsLaw H] F) (i : ι) :
    (fun z => G z i) =ᵐ[gibbsLaw H] partialAt F i := by
  apply (tilted_absolutelyContinuous _ _).ae_le
  have hZF' : Z =ᵐ[volume] F := (absolutelyContinuous_tilted hd.1).ae_le hZF
  have hG : LocallyIntegrable (fun z => G z i) volume :=
    locallyIntegrable_iff.mpr fun K hK => by
      let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      exact (locality_local_memLp hH hd (hZ.2.1 i) hK).integrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hG (smoothPartial hF i).continuous.locallyIntegrable
  intro ψ hψ hψc
  have hψ' : ContDiff ℝ ∞ (fun z => (ψ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hψc' : HasCompactSupport (fun z => (ψ z : ℂ)) := hψc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have h₁ : Integrable (fun z => partialAt F i z * (ψ z : ℂ)) volume :=
    ((smoothPartial hF i).continuous.mul hψ'.continuous).integrable_of_hasCompactSupport hψc'.mul_left
  have h₂ : Integrable (fun z => F z * partialAt (fun y => (ψ y : ℂ)) i z) volume :=
    (hF.continuous.mul (smoothPartial hψ' i).continuous).integrable_of_hasCompactSupport
      (compactPartial hψc' i).mul_left
  have h₃ : Integrable (fun z => F z * (ψ z : ℂ)) volume :=
    (hF.continuous.mul hψ'.continuous).integrable_of_hasCompactSupport hψc'.mul_left
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun z _ => hF.differentiable (by simp) z) (fun z _ => hψ'.differentiable (by simp) z)
  have he (z : ι → ℝ) : partialAt (fun y => (ψ y : ℂ)) i z = ((partialAt ψ i z : ℝ) : ℂ) :=
    congrArg (fun D : (ι → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
      (Complex.ofRealCLM.hasFDerivAt.comp z ((hψ.differentiable (by simp) z).hasFDerivAt)).fderiv
  change (∫ z, F z * partialAt (fun y => (ψ y : ℂ)) i z) =
    -(∫ z, partialAt F i z * (ψ z : ℂ)) at hIBP
  simp_rw [he] at hIBP
  have hWeak := (hZ.2.2 ψ hψ hψc i).2.2
  have hInt : (∫ z, Z z * ((partialAt ψ i z : ℝ) : ℂ)) =
      ∫ z, F z * ((partialAt ψ i z : ℝ) : ℂ) :=
    integral_congr_ae (hZF'.mono fun z hz => congrArg (fun w : ℂ => w * (partialAt ψ i z : ℝ)) hz)
  rw [hInt, hIBP] at hWeak
  simpa only [Complex.real_smul, mul_comm] using (neg_injective hWeak).symm

/-- Smooth representatives of the scalar resolvent and agreement of all
their classical partials with the response gradients at paper line 4954. -/
private theorem locality_response_smooth {H : (ι → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {Z X : (ι → ℝ) → ℂ} {gradX : ι → ℂ} {G : (ι → ℝ) → ι → ℂ} {r A : ℝ}
    (hX : ContDiff ℝ ∞ X) (hXL : MemLp X 2 (gibbsLaw H))
    (hZ : IsResponse (gibbsLaw H) X gradX r A Z G) :
    ∃ F : (ι → ℝ) → ℂ, ContDiff ℝ ∞ F ∧ Z =ᵐ[gibbsLaw H] F ∧
      ∀ i, (fun z => G z i) =ᵐ[gibbsLaw H] partialAt F i := by
  let s := (r ^ 2)⁻¹
  let Q := fun z => (A : ℂ) * X z
  have hQ : MemLp Q 2 (gibbsLaw H) := hXL.const_mul _
  have hK : IsWeakGenerator (gibbsLaw H) Z G (fun z => (s : ℂ) * Z z - Q z) := by
    refine ⟨hZ.2.1, (hZ.2.1.1.const_mul (s : ℂ)).sub hQ, ?_⟩
    intro ψ Gψ hψ
    have pair {Y : (ι → ℝ) → ℂ} (hY : MemLp Y 2 (gibbsLaw H)) :
        Integrable (fun z => conj (ψ z) * Y z) (gibbsLaw H) := by
      have h := hψ.1.norm.integrable_mul hY.norm
      refine h.mono' ((Complex.continuous_conj.comp_aestronglyMeasurable hψ.1.aestronglyMeasurable).mul
        hY.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Complex.norm_conj, Pi.mul_apply]
    have h := hZ.2.2.2 ψ Gψ hψ
    unfold l2Inner at h ⊢
    simp_rw [mul_sub, mul_left_comm (conj (ψ _)) (s : ℂ), Q, mul_left_comm (conj (ψ _)) (A : ℂ)]
    rw [integral_sub ((pair hZ.2.1.1).const_mul _) ((pair hXL).const_mul _),
      integral_const_mul, integral_const_mul]
    linear_combination h
  obtain ⟨F, hF, hEq⟩ := locality_weak_response_smooth hH hd s (contDiff_const.mul hX) hQ hK
  exact ⟨F, hF, hEq, locality_smooth_rep_gradient hH.continuous hd hZ.2.1 hF hEq⟩


private theorem locality_weighted_classical_ibp {H ψ : (ι → ℝ) → ℝ} {a : (ι → ℝ) → ℂ}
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
  have htc : HasCompactSupport test := hcψ.comp_left (g := Complex.ofReal) Complex.ofReal_zero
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
private theorem locality_smooth_rep_generator {H : (ι → ℝ) → ℝ}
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
    hvol.ae_le (locality_smooth_rep_gradient hH.continuous hd h.1 hF hZF i)
  have hEq : (fun z => (d z : ℂ) * LF z) =ᵐ[volume] fun z => (d z : ℂ) * K₀ z := by
    apply ae_eq_of_integral_contDiff_smul_eq (hdC.mul hLF).locallyIntegrable (hdC.mul hK).locallyIntegrable
    intro ψ hψ hψc
    let : IsProbabilityMeasure (gibbsLaw H) := isProbabilityMeasure_tilted hd.1
    have hw := h.2.2 _ _ (locality_smooth_test_weakGrad hψ hψc)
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
          (((compactPartial hψc i).comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right).mul_left
    have rhs (i : ι) : Integrable (fun z => (ψ z : ℂ) * ((d z : ℂ) *
        (partialAt (partialAt F i) i z - (partialAt H i z : ℝ) * partialAt F i z))) volume :=
      ((Complex.continuous_ofReal.comp hψ.continuous).mul (hdC.mul
        ((smoothPartial (smoothPartial hF i) i).continuous.sub
          ((Complex.continuous_ofReal.comp (smoothPartial hH i).continuous).mul
            (smoothPartial hF i).continuous)))).integrable_of_hasCompactSupport
              ((hψc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right)
    rw [hleft, hright, integral_finsetSum _ (fun i _ => lhs i)] at hh
    have hibp (i : ι) :
        (∫ z, (d z : ℂ) * (((partialAt ψ i z : ℝ) : ℂ) * partialAt F i z)) =
          -(∫ z, (ψ z : ℂ) * ((d z : ℂ) *
            (partialAt (partialAt F i) i z - (partialAt H i z : ℝ) * partialAt F i z))) :=
      locality_weighted_classical_ibp hH hψ hψc (smoothPartial hF i) i
    change (∑ i, ∫ z, (d z : ℂ) * (((partialAt ψ i z : ℝ) : ℂ) * partialAt F i z)) = _ at hh
    simp_rw [hibp] at hh
    rw [Finset.sum_neg_distrib] at hh
    rw [← integral_finsetSum _ (fun i _ => rhs i)] at hh
    simpa only [Complex.real_smul, LF, Pi.mul_apply, Finset.mul_sum] using neg_injective hh
  have he := Measure.eq_of_ae_eq hEq (hdC.mul hLF) (hdC.mul hK)
  intro z
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (congrFun he z)


end

variable {L : ℕ} [NeZero L]

public theorem locality_density (h : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g) :
    HasGibbsDensity (gibbsEnergy L mass g) := by
  have aux (N : ℕ) [NeZero N] (he : N = levelSide L 1 0 0) :
      HasGibbsDensity (gibbsEnergy N mass g) := by
    subst N
    exact (h 1 L 0 mass g hg).1
  exact aux L (by simp [levelSide])

private theorem locality_site_memLp (mass g : ℝ) (hg : 0 < g)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) (i : TorusSite L) :
    MemLp (fun φ : TorusField L => φ i) 2 (torusGibbs L mass g) := by
  have hc : Continuous (fun φ : TorusField L => φ i) := continuous_apply i
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  rw [torusGibbs, integrable_tilted_iff hd.1]
  let c := (2 - mass / 2) ^ 2 / g
  let f (z : ℝ) := Real.exp (c - z ^ 2)
  have hf : Integrable f := by
    simpa only [f, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  have hprod : Integrable (fun φ : TorusField L => ∏ j, f (φ j)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ => f) (fun _ => hf)
  apply hprod.mono'
  · exact (((OneForm.smoothGibbsEnergy (L := L) mass g).continuous.neg.rexp).mul
      (hc.norm.pow 2)).aestronglyMeasurable
  · filter_upwards with φ
    change ‖Real.exp (-gibbsEnergy L mass g φ) * ‖φ i‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
    have hi : φ i ^ 2 ≤ Real.exp (φ i ^ 2) := (Real.add_one_le_exp _).trans'
      (le_add_of_nonneg_right zero_le_one)
    refine (mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : φ i ^ 2 ≤ ∑ j, φ j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (φ j)) (Finset.mem_univ i)
    have henergy : ∑ j, (2 * φ j ^ 2 - c) ≤ gibbsEnergy L mass g φ := by
      unfold gibbsEnergy
      apply Finset.sum_le_sum
      intro j _
      have hq : 0 ≤ g / 4 * (φ j ^ 2 - 2 * (2 - mass / 2) / g) ^ 2 := by positivity
      have hexpand : g / 4 * (φ j ^ 2 - 2 * (2 - mass / 2) / g) ^ 2 =
          g / 4 * φ j ^ 4 - (2 - mass / 2) * φ j ^ 2 + c := by
        dsimp [c]
        field_simp
        ring
      rw [hexpand] at hq
      have hgrad : 0 ≤ ∑ k, torusGrad L φ j k ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [hq, hgrad]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at henergy ⊢
    linarith only [hsum, henergy]

/-- At each positive length the response has a smooth representative satisfying
(e.ZR) pointwise, with the original scale factor of line 360. -/
public theorem locality_smooth_response (hFlow : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g)
    (k : TorusSite L) {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ} {R A : ℝ}
    (hZ : IsResponse (torusGibbs L mass g) (wave k) (waveCoeff k) R A Z G) :
    ∃ F : TorusField L → ℂ, ContDiff ℝ ∞ F ∧ Z =ᵐ[torusGibbs L mass g] F ∧
      (∀ i, (fun φ => G φ i) =ᵐ[torusGibbs L mass g] partialAt F i) ∧
      ∀ φ, (∑ i, (partialAt (partialAt F i) i φ -
        ((partialAt (gibbsEnergy L mass g) i φ : ℝ) : ℂ) * partialAt F i φ)) =
        (((R ^ 2)⁻¹ : ℝ) : ℂ) * F φ - (A : ℂ) * wave k φ := by
  let H := gibbsEnergy L mass g
  let μ := gibbsLaw H
  let s : ℂ := (((R ^ 2)⁻¹ : ℝ) : ℂ)
  have hH := OneForm.smoothGibbsEnergy (L := L) mass g
  have hd : HasGibbsDensity H := locality_density hFlow mass g hg
  have hX : ContDiff ℝ ∞ (wave k) := by
    unfold wave
    refine ContDiff.sum fun i _ => contDiff_const.mul ?_
    exact Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite L => ℝ) i).contDiff
  have hXL : MemLp (wave k) 2 μ := by
    unfold wave
    exact memLp_finsetSum _ fun i _ => ((locality_site_memLp mass g hg hd i).ofReal).const_mul _
  have hgen : IsWeakGenerator μ Z G (fun φ => s * Z φ - (A : ℂ) * wave k φ) := by
    refine ⟨hZ.2.1, (hZ.2.1.1.const_mul s).sub (hXL.const_mul _), ?_⟩
    intro ψ Gψ hψ
    have h := hZ.2.2.2 ψ Gψ hψ
    have h1 := (OneForm.integrableInner hψ.1 hZ.2.1.1).const_mul s
    have h2 := (OneForm.integrableInner hψ.1 hXL).const_mul (A : ℂ)
    unfold l2Inner at h ⊢
    simp_rw [mul_sub, mul_left_comm (conj (ψ _)) s, mul_left_comm (conj (ψ _)) (A : ℂ)]
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]
    change l2InnerField μ Gψ G + s * (∫ φ, conj (ψ φ) * Z φ ∂μ) =
      (A : ℂ) * (∫ φ, conj (ψ φ) * wave k φ ∂μ) at h
    linear_combination h
  obtain ⟨F, hF, hZF, hG⟩ := locality_response_smooth hH hd hX hXL hZ
  refine ⟨F, hF, hZF, hG, locality_smooth_rep_generator hH hd hgen hF hZF ?_ ?_⟩
  · exact ((contDiff_const.mul hF).sub (contDiff_const.mul hX)).continuous
  · exact hZF.mono fun _ hz => by dsimp only; rw [hz]

end Phi44.Proofs
