module

public import Phi44.Defs.S12.Response
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.P1.OU.ResponseDistribution
import Phi44.Proofs.P1.OU.ResponseElliptic
import Phi44.Proofs.S12.OneForm.Cutoff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth representatives for weak response equations

For the scalar equation in paper line 4954, first multiply the unknown by
the Gibbs density. In Euclidean coordinates this gives the distributional
equation with constant principal part to which local regularity applies.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal ComplexConjugate

namespace Phi44.Proofs

open OneForm (smoothPartial compactPartial)
open OURegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem ou_local_memLp {H : (ι → ℝ) → ℝ}
    (hH : Continuous H) (hd : HasGibbsDensity H)
    {Z : (ι → ℝ) → ℂ} (hZ : MemLp Z 2 (gibbsLaw H))
    {K : Set (ι → ℝ)} (hK : IsCompact K) : MemLp Z 2 (volume.restrict K) := by
  apply (memLp_indicator_iff_restrict hK.measurableSet).mp
  apply OneForm.gibbsMemLpCompact hH hd (hZ.indicator hK.measurableSet)
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal Set.support_indicator_subset hK.isClosed)

omit [DecidableEq ι] in
private theorem ou_weight_local_memLp {H : (ι → ℝ) → ℝ}
    (hH : Continuous H) (hd : HasGibbsDensity H)
    {Z : (ι → ℝ) → ℂ} (hZ : MemLp Z 2 (gibbsLaw H))
    {K : Set (ι → ℝ)} (hK : IsCompact K) :
    MemLp (fun z => (Real.exp (-H z) : ℂ) * Z z) 2 (volume.restrict K) := by
  have hc : Continuous (fun z => (Real.exp (-H z) : ℂ)) :=
    Complex.continuous_ofReal.comp hH.neg.rexp
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.fun_mul (p := ∞) (memLp_top_of_bound hc.aestronglyMeasurable B
    (ae_restrict_of_forall_mem hK.measurableSet hB)) (ou_local_memLp hH hd hZ hK)

private theorem ou_distribution_complex {H : (ι → ℝ) → ℝ}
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
  have hcr : HasCompactSupport ψr := hcψ.comp_left Complex.zero_re
  have hci : HasCompactSupport ψi := hcψ.comp_left Complex.zero_im
  have hU : LocallyIntegrable U volume :=
    locallyIntegrable_iff.mpr fun K₀ hK₀ => by
      let : IsFiniteMeasure (volume.restrict K₀) := isFiniteMeasure_restrict.mpr hK₀.measure_lt_top.ne
      exact (ou_weight_local_memLp hH.continuous hd hZ.1.1 hK₀).integrable (by norm_num)
  have hV : LocallyIntegrable V volume :=
    locallyIntegrable_iff.mpr fun K₀ hK₀ => by
      let : IsFiniteMeasure (volume.restrict K₀) := isFiniteMeasure_restrict.mpr hK₀.measure_lt_top.ne
      exact (ou_weight_local_memLp hH.continuous hd hZ.2.1 hK₀).integrable (by norm_num)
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
        exact ((compactPartial (compactPartial hcv i) i).comp_left Complex.ofReal_zero).add hInd
    exact hs Finset.univ
  have hB (v : (ι → ℝ) → ℝ) (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) (i : ι) :
      Continuous (fun z => ((partialAt H i z * partialAt v i z : ℝ) : ℂ)) ∧
        HasCompactSupport (fun z => ((partialAt H i z * partialAt v i z : ℝ) : ℂ)) :=
    ⟨Complex.continuous_ofReal.comp ((smoothPartial hH i).continuous.mul (smoothPartial hv i).continuous),
     ((compactPartial hcv i).mul_left (f := partialAt H i)).comp_left Complex.ofReal_zero⟩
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
      (Complex.continuous_ofReal.comp hi.continuous) (hcr.comp_left Complex.ofReal_zero)
      (hci.comp_left Complex.ofReal_zero)]
  simp_rw [fun i => hcombine hU (hB _ hr hcr i).1 (hB _ hi hci i).1
    (hB _ hr hcr i).2 (hB _ hi hci i).2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have er := ou_response_distribution hH hd hr hcr hZ
  have ei := ou_response_distribution hH hd hi hci hZ
  change (∫ z, U z * ∑ i, ((partialAt (partialAt ψr i) i z : ℝ) : ℂ)) = _ at er
  change (∫ z, U z * ∑ i, ((partialAt (partialAt ψi i) i z : ℝ) : ℂ)) = _ at ei
  rw [er, ei]
  ring

private theorem ou_euc_partial {ψ : (ι → ℝ) → ℂ}
    (i : ι) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y => ψ (EuclideanSpace.equiv ι ℝ y)) x (EuclideanSpace.basisFun ι ℝ i) =
      partialAt ψ i (EuclideanSpace.equiv ι ℝ x) := by
  let T := EuclideanSpace.equiv ι ℝ
  change fderiv ℝ (ψ ∘ T) x _ = _
  rw [T.comp_right_fderiv, EuclideanSpace.basisFun_apply]
  rfl

/-- A weak response with smooth forcing has a smooth Gibbs-a.e. representative.
The zero-order term is written as `s Z` to match the resolvent equation. -/
public theorem ou_weak_response_smooth {H : (ι → ℝ) → ℝ}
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
        (ou_weight_local_memLp hH.continuous hd hZ.1.1 hC)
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
      exact ou_euc_partial i x
    have h₂ (i : ι) (x : EuclideanSpace ℝ ι) :
        fderiv ℝ (fun y => partialAt ψ' i (T y)) x (EuclideanSpace.basisFun ι ℝ i) =
          partialAt (partialAt ψ' i) i (T x) := ou_euc_partial i x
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
    have hD := ou_distribution_complex hH hd hZ hψ' hcψ'
    change _ = _ + (∫ z, (d z : ℂ) * ((s : ℂ) * Z z - X z) * ψ' z) at hD
    rw [hD]
    have hv {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 (gibbsLaw H)) :
        Integrable (fun z => (d z : ℂ) * f z * ψ' z) volume := by
      have hh : LocallyIntegrable (fun z => (d z : ℂ) * f z) volume :=
        locallyIntegrable_iff.mpr fun K hK => by
          let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
          exact (ou_weight_local_memLp hH.continuous hd hf hK).integrable (by norm_num)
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
public theorem ou_smooth_rep_gradient {H : (ι → ℝ) → ℝ}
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
      exact (ou_local_memLp hH hd (hZ.2.1 i) hK).integrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hG (smoothPartial hF i).continuous.locallyIntegrable
  intro ψ hψ hψc
  have hψ' : ContDiff ℝ ∞ (fun z => (ψ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hψc' : HasCompactSupport (fun z => (ψ z : ℂ)) := hψc.comp_left Complex.ofReal_zero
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
public theorem ou_response_smooth {H : (ι → ℝ) → ℝ}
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
  obtain ⟨F, hF, hEq⟩ := ou_weak_response_smooth hH hd s (contDiff_const.mul hX) hQ hK
  exact ⟨F, hF, hEq, ou_smooth_rep_gradient hH.continuous hd hZ.2.1 hF hEq⟩

end Phi44.Proofs
