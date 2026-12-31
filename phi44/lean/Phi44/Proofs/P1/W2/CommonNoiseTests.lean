module

public import Phi44.Proofs.P1.W2.CommonNoiseIdentity
public import Phi44.Proofs.P1.W2.FourierKernelTrace
import Phi44.Proofs.P1.W2.CellIntegral
import Phi44.Defs.P1.Sanity

/-! Identification of the test-function readouts of the localized
covariance factors in paper lines 3397–3399. -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal ComplexConjugate RealInnerProductSpace

namespace Phi44.Proofs.W2

open Phi44.Proofs.GFF

local notation "E" => E4
local notation "X" => Fin 4 → ℝ
local notation "kappa" => (2 * Real.pi)

private theorem kappa_pos : 0 < kappa := by positivity

private theorem angular_continuumWave (ξ x : E) :
    conj (continuumWave (kappa • ξ) (kappa⁻¹ • x)) =
      (‖kappa • ξ‖⁻¹ : ℝ) • Complex.exp (-(Complex.I * (⟪x, kappa • ξ⟫ : ℂ))) := by
  rw [continuumWave, wave, inner_smul_left, RCLike.conj_to_real, ← mul_assoc,
    mul_inv_cancel₀ kappa_pos.ne', one_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.real_smul, mul_comm]

private theorem weighted_test_integral {Q : Set X} (u : TestFn Q) {θ : E → ℂ}
    (hθ : ∀ x ∈ Q, θ (kappa⁻¹ • (toLp 2 x : E)) = 1) (V : E → ℂ) :
    (∫ x : E, conj (θ (kappa⁻¹ • x) * V x) * (u (ofLp x) : ℂ)) =
      ∫ x : E, conj (V x) * (u (ofLp x) : ℂ) := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : ofLp x ∈ Q
  · have hh : θ (kappa⁻¹ • x) = 1 := hθ (ofLp x) hx
    rw [hh, one_mul]
  · have hzero : u (ofLp x) = 0 := image_eq_zero_of_notMem_tsupport fun hx' =>
      hx (interior_subset (u.tsupport_subset hx'))
    simp only [hzero, Complex.ofReal_zero, mul_zero]

private theorem continuumTestIntegral {Q : Set X} (u : TestFn Q) (ξ : E) :
    (∫ x : E, conj (continuumWave (kappa • ξ) (kappa⁻¹ • x)) * (u (ofLp x) : ℂ)) =
      (‖kappa • ξ‖⁻¹ : ℝ) • fourierR4 u (ofLp (kappa • ξ)) := by
  simp_rw [angular_continuumWave, smul_mul_assoc, integral_smul]
  congr 1
  let F (x : X) := fourierIntegrand u (ofLp (kappa • ξ)) x
  change _ = ∫ x, F x
  rw [← (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 X).symm.measurableEmbedding F]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [F, fourierIntegrand, PiLp.inner_apply, Real.inner_apply, mul_comm (x _)]

private theorem lp_enormSq' (h : Frequency) :
    ‖h‖ₑ ^ 2 = ∫⁻ p, ‖h p‖ₑ ^ 2 := by
  rw [Lp.enorm_def]
  have hx := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable h)
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at hx
  change _ ^ ((2 : ℕ) : ℝ) = ∫⁻ p, ‖h p‖ₑ ^ ((2 : ℕ) : ℝ) at hx
  simpa only [ENNReal.rpow_natCast] using hx

/-- An operator realizing the continuum waves on tests has precisely the
variance in the continuum law. -/
theorem continuumFactor_variance {s ν : ℝ} (hν : 0 < ν) {Q : Set X} {θ : E → ℂ}
    (hθ : ∀ x ∈ Q, θ (kappa⁻¹ • (toLp 2 x : E)) = 1) {A : Frequency →L[ℝ] Frequency}
    (hA : ∀ u : TestFn Q, ⇑(A (traceTestFrequency s Q u)) =ᵐ[volume]
      fun p => ∫ x : E, conj ((Real.sqrt ν)⁻¹ • (θ (kappa⁻¹ • x) *
        continuumWave (kappa • p) (kappa⁻¹ • x))) * (u (ofLp x) : ℂ)) (u : TestFn Q) :
    ‖A (traceTestFrequency s Q u)‖ₑ ^ 2 = gffVariance ν u := by
  have he (p : E) :
      (∫ x : E, conj ((Real.sqrt ν)⁻¹ • (θ (kappa⁻¹ • x) *
        continuumWave (kappa • p) (kappa⁻¹ • x))) * (u (ofLp x) : ℂ)) =
      ((Real.sqrt ν * ‖kappa • p‖)⁻¹ : ℝ) • fourierR4 u (ofLp (kappa • p)) := by
    have h := weighted_test_integral u hθ (fun x => continuumWave (kappa • p) (kappa⁻¹ • x))
    calc
      _ = (Real.sqrt ν)⁻¹ • ∫ x : E, conj (θ (kappa⁻¹ • x) *
          continuumWave (kappa • p) (kappa⁻¹ • x)) * (u (ofLp x) : ℂ) := by
        rw [← integral_smul]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        dsimp only
        rw [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.real_smul, mul_assoc]
      _ = _ := by
        rw [h, continuumTestIntegral, smul_smul, mul_inv]
  -- Express both variances as angular integrals with the Lebesgue Jacobian.
  let J (q : E) := ‖fourierR4 u (ofLp q)‖ₑ ^ 2 / ENNReal.ofReal (ν * ‖q‖ ^ 2)
  have hn (q : E) : ‖q‖ = euclidNorm (ofLp q) := by
    rw [EuclideanSpace.norm_eq, euclidNorm]
    simp only [Real.norm_eq_abs, sq_abs]
  have hj : (∫⁻ p, J (kappa • p)) = gffVariance ν u := by
    rw [lintegral_angular_scale J, gffVariance]
    congr 1
    let j (p : X) := ‖fourierR4 u p‖ₑ ^ 2 / ENNReal.ofReal (ν * euclidNorm p ^ 2)
    have hrec (q : E) : J q = j (ofLp q) := by simp only [J, j, hn]
    simp_rw [hrec]
    exact (PiLp.volume_preserving_ofLp (Fin 4)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 X).symm.measurableEmbedding j
  rw [← hj, lp_enormSq']
  apply lintegral_congr_ae
  filter_upwards [hA u, (volume : Measure E).ae_ne 0] with p hp hp₀
  rw [hp, he]
  have hnorm : 0 < ‖kappa • p‖ := norm_pos_iff.mpr (smul_ne_zero kappa_pos.ne' hp₀)
  rw [enorm_smul, mul_pow, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity), inv_pow, mul_pow, Real.sq_sqrt hν.le]
  unfold J
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity), mul_comm]

private theorem integral_complex_cellWeights {Q : Set X} (u : TestFn Q) (R : ℝ)
    (v : Site →₀ ℝ)
    (hv : ∀ φ : Field, Integrable (fun x => rescaledField R φ x * u x) ∧
        (∫ x, rescaledField R φ x * u x) = finsuppPairing v φ)
    (a : Site → ℂ) :
    Integrable (fun x : X => (R • a (fun i => ⌊R * x i⌋)) * (u x : ℂ)) ∧
      (∫ x : X, (R • a (fun i => ⌊R * x i⌋)) * (u x : ℂ)) = v.sum (fun y r => r • a y) := by
  let f (x : X) := rescaledField R (fun y => (a y).re) x * u x
  let g (x : X) := rescaledField R (fun y => (a y).im) x * u x
  have hf : Integrable f := (hv _).1
  have hg : Integrable g := (hv _).1
  have he (x : X) : (R • a (fun i => ⌊R * x i⌋)) * (u x : ℂ) =
      (f x : ℂ) + Complex.I * (g x : ℂ) := by
    let y : Site := fun i => ⌊R * x i⌋
    change (R • a y) * (u x : ℂ) = _
    dsimp only [f, g, rescaledField]
    change (R • a y) * (u x : ℂ) = ((R * (a y).re * u x : ℝ) : ℂ) +
      Complex.I * ((R * (a y).im * u x : ℝ) : ℂ)
    calc
      _ = (R : ℂ) * ((a y).re + Complex.I * (a y).im) * (u x : ℂ) := by
        rw [← Complex.real_smul, mul_comm Complex.I, Complex.re_add_im]
      _ = _ := by push_cast; ring
  have hf' : Integrable (fun x => (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have hg' : Integrable (fun x => (g x : ℂ)) := Complex.ofRealCLM.integrable_comp hg
  simp_rw [he]
  refine ⟨hf'.add (hg'.const_mul _), ?_⟩
  rw [integral_add hf' (hg'.const_mul _), integral_const_mul]
  have hfc : (∫ x, (f x : ℂ)) = Complex.ofReal (∫ x, f x) := integral_ofReal (f := f)
  have hgc : (∫ x, (g x : ℂ)) = Complex.ofReal (∫ x, g x) := integral_ofReal (f := g)
  rw [hfc, hgc, (hv (fun y => (a y).re)).2, (hv (fun y => (a y).im)).2]
  simp only [finsuppPairing, Finsupp.sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by
    rw [Complex.real_smul, mul_left_comm, ← mul_add, mul_comm Complex.I, Complex.re_add_im]

private theorem latticeNoiseKernel_sum_ae {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) (v : Site →₀ ℝ) :
    ⇑(v.sum fun y c => c • latticeNoiseKernel hν hR hω y) =ᵐ[volume]
      (fun p => v.sum fun y c => c • latticeNoiseIntegrand ν R y p) := by
  unfold Finsupp.sum
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (y : Site) : ∀ᵐ p ∂volume,
      (v y • latticeNoiseKernel hν hR hω y) p = v y • latticeNoiseIntegrand ν R y p := by
    filter_upwards [Lp.coeFn_smul (v y) (latticeNoiseKernel hν hR hω y),
      latticeNoiseKernel_ae hν hR hω y] with p h₁ h₂
    simpa only [Pi.smul_apply, h₂] using h₁
  filter_upwards [(Filter.eventually_all_finset v.support).2 (fun y _ => h y)] with p hp
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hp

/-- On every smooth test, the localized difference factor is exactly the
lattice cell kernel minus the continuum covariance factor. -/
theorem commonNoiseFactors_test {s ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone)
    {Q : Set X} {θ : E → ℂ} (hθ : ∀ x ∈ Q, θ (kappa⁻¹ • (toLp 2 x : E)) = 1)
    {A D : Frequency →L[ℝ] Frequency} (u : TestFn Q)
    (hA : ⇑(A (traceTestFrequency s Q u)) =ᵐ[volume]
      fun p => ∫ x : E, conj ((Real.sqrt ν)⁻¹ • (θ (kappa⁻¹ • x) *
        continuumWave (kappa • p) (kappa⁻¹ • x))) * (u (ofLp x) : ℂ))
    (hD : ⇑(D (traceTestFrequency s Q u)) =ᵐ[volume]
      fun p => ∫ x : E, conj ((Real.sqrt ν)⁻¹ • (θ (kappa⁻¹ • x) *
        commonNoiseWave R (kappa • p) (kappa⁻¹ • x))) * (u (ofLp x) : ℂ))
    (v : Site →₀ ℝ)
    (hv : ∀ φ : Field, Integrable (fun x => rescaledField R φ x * u x) ∧
      (∫ x, rescaledField R φ x * u x) = finsuppPairing v φ) :
    v.sum (fun y c => c • latticeNoiseKernel hν hR hω y) =
      A (traceTestFrequency s Q u) + D (traceTestFrequency s Q u) := by
  apply Lp.ext
  filter_upwards [latticeNoiseKernel_sum_ae hν hR hω v, hA, hD,
    Lp.coeFn_add (A (traceTestFrequency s Q u)) (D (traceTestFrequency s Q u))] with p hvp hpa hpd hadd
  rw [hvp, hadd, Pi.add_apply, hpa, hpd]
  let g (x : E) := ((Real.sqrt ν)⁻¹ : ℝ) • conj (continuumWave (kappa • p) (kappa⁻¹ • x)) * (u (ofLp x) : ℂ)
  let f (x : E) := (R • latticeNoiseIntegrand ν R (fun i => ⌊R * x i⌋) p) * (u (ofLp x) : ℂ)
  have hgi : Integrable g := by
    have hu : Integrable (fun x : E => (u (ofLp x) : ℂ)) :=
      (PiLp.volume_preserving_ofLp (Fin 4)).integrable_comp_of_integrable
        (Complex.ofRealCLM.integrable_comp (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport))
    have hm : Measurable (fun x => ((Real.sqrt ν)⁻¹ : ℝ) • conj (continuumWave (kappa • p) (kappa⁻¹ • x))) :=
      ((Complex.conjCLE.continuous.measurable : Measurable (conj : ℂ → ℂ)).comp
        (measurable_continuumWave.comp
          (measurable_const.prodMk ((measurable_id : Measurable (id : E → E)).const_smul kappa⁻¹)))).const_smul
        ((Real.sqrt ν)⁻¹ : ℝ)
    exact hu.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [norm_smul, Complex.norm_conj, continuumWave_norm])
  obtain ⟨hfi, hfi'⟩ := integral_complex_cellWeights u R v hv (fun y => latticeNoiseIntegrand ν R y p)
  have hmp := PiLp.volume_preserving_ofLp (Fin 4)
  have hF : Integrable f := hmp.integrable_comp_of_integrable hfi
  have hfiE : (∫ x, f x) = v.sum (fun y c => c • latticeNoiseIntegrand ν R y p) :=
    (hmp.integral_comp (MeasurableEquiv.toLp 2 X).symm.measurableEmbedding
      (fun x : X => (R • latticeNoiseIntegrand ν R (fun i => ⌊R * x i⌋) p) * (u x : ℂ))).trans hfi'
  rw [← hfiE]
  have he (V : E → ℂ) :
      (∫ x : E, conj ((Real.sqrt ν)⁻¹ • (θ (kappa⁻¹ • x) * V x)) * (u (ofLp x) : ℂ)) =
        ∫ x : E, ((Real.sqrt ν)⁻¹ : ℝ) • conj (V x) * (u (ofLp x) : ℂ) := by
    calc
      _ = (Real.sqrt ν)⁻¹ • ∫ x : E, conj (θ (kappa⁻¹ • x) * V x) * (u (ofLp x) : ℂ) := by
        rw [← integral_smul]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        dsimp only
        rw [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.real_smul, mul_assoc]
      _ = _ := by rw [weighted_test_integral u hθ, ← integral_smul]; simp only [smul_mul_assoc]
  rw [he, he]
  change _ = (∫ x, g x) + _
  have hid (x : E) :
      ((Real.sqrt ν)⁻¹ : ℝ) • conj (commonNoiseWave R (kappa • p) (kappa⁻¹ • x)) *
          (u (ofLp x) : ℂ) = f x - g x := by
    rw [commonNoiseWave_identity hR, sub_mul]
  simp_rw [hid]
  rw [integral_sub hF hgi]
  ring

end Phi44.Proofs.W2
