module

public import Phi44Eps.Proofs.S17.Long.Exact
public import Phi44Eps.Proofs.S16.Size.Tails
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Laws.Tower
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Mobility.Form
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.Noise.Fixed
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.Windows.Bounds
import Phi44Eps.Proofs.S17.Sites.Near
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Moments of the comparison function

Paper `paper/phi44eps.tex`, proof of Lemma 17.7 (lines 7340 and 7350). In `L^m(R,h)`, `‖f_t(h_t)‖ ≤ ‖Y_b‖ + C_m ℓ^α (d_t)^{1/2} |b|` (`eLpNorm_fmn_le`): the conditional mean is a contraction, and the second term of `f_t`
is the conditional mean of `⟨b,ζ_t⟩` for the Gaussian noise `ζ_t = h_t - h - D_{t,R}φ` with the covariance `D_{t,R} ≤ d_t`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

open NoiseLayer NaturalSize

section Gauss

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The noise is centred. -/
private theorem gauss_apply (S : Matrix X X ℝ) (x : X) : MemLp (fun z : X → ℝ => z x) 2 (centredGaussian S) ∧ ∫ z, z x ∂centredGaussian S = 0 := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  refine ⟨(memLp_pi_iff.1 (IsGaussian.memLp_id (centredGaussian S) 2 (by simp))) x, ?_⟩
  have h1 : Integrable (fun y : EuclideanSpace ℝ X => y) (multivariateGaussian 0 S) := IsGaussian.integrable_id
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm h1
  rw [integral_id_multivariateGaussian] at h2
  have hm : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) (multivariateGaussian 0 S) := (WithLp.measurable_ofLp 2 _).aemeasurable
  rw [centredGaussian, integral_map hm (measurable_pi_apply x).aestronglyMeasurable]
  simpa using h2

/-- The exponential moments of a centred Gaussian vector. -/
private theorem gauss_exp {S : Matrix X X ℝ} (hS : S.PosSemidef) (v : X → ℝ) :
    Integrable (fun z : X → ℝ => Real.exp (v ⬝ᵥ z)) (centredGaussian S) ∧ ∫ z, Real.exp (v ⬝ᵥ z) ∂centredGaussian S = Real.exp (v ⬝ᵥ (S *ᵥ v) / 2) := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  have hL (x : X) := (gauss_apply S x).1
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ x, v x • (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ)
  have e : (fun z : X → ℝ => v ⬝ᵥ z) = L := by
    funext z
    simp only [L, dotProduct, _root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hlaw : HasLaw (fun z : X → ℝ => v ⬝ᵥ z) (gaussianReal (∫ z, v ⬝ᵥ z ∂centredGaussian S) (Var[fun z : X → ℝ => v ⬝ᵥ z; centredGaussian S]).toNNReal) (centredGaussian S) := by
    rw [e]
    exact ⟨L.continuous.aemeasurable, IsGaussian.map_eq_gaussianReal L⟩
  have h0 : ∫ z, v ⬝ᵥ z ∂centredGaussian S = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun x _ => ((hL x).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, (gauss_apply S _).2, mul_zero, Finset.sum_const_zero]
  have hv : Var[fun z : X → ℝ => v ⬝ᵥ z; centredGaussian S] = v ⬝ᵥ (S *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [variance_fun_sum' fun x _ => (hL x).const_mul (v x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, ObsLaws.centredGaussian_cov hS]
    ring
  have h1 := mgf_gaussianReal hlaw 1
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), h0, hv] at h1
  simp only [mgf, one_mul, mul_one, one_pow, zero_add] at h1
  refine ⟨?_, h1⟩
  by_contra hn
  rw [integral_undef hn] at h1
  exact (Real.exp_pos _).ne h1

/-- `‖⟨b,ζ⟩‖_m ≤ C_m ⟨b,Sb⟩^{1/2}`. -/
private theorem gauss_norm {S : Matrix X X ℝ} (hS : S.PosSemidef) (b : X → ℝ) {m : ℝ} (hm : 1 ≤ m) :
    eLpNorm (fun z : X → ℝ => b ⬝ᵥ z) (.ofReal m) (centredGaussian S) ≤ .ofReal (expMoment m * √(b ⬝ᵥ (S *ᵥ b))) := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  have hm0 : Measurable fun z : X → ℝ => b ⬝ᵥ z := by
    unfold dotProduct
    fun_prop
  refine eLpNorm_le_of_exp hm0.aestronglyMeasurable (by simpa using hS.dotProduct_mulVec_nonneg b) hm fun t => ?_
  have h1 := gauss_exp hS (t • b)
  simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at h1
  refine ⟨h1.1, h1.2.le.trans (Real.exp_le_exp.2 (le_of_eq ?_))⟩
  ring

end Gauss

section Jensen

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem enorm_integral_rpow_le {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) {m : ℝ} (hm : 1 ≤ m) : ‖∫ x, g x ∂μ‖ₑ ^ m ≤ ∫⁻ x, ‖g x‖ₑ ^ m ∂μ := by
  have hm0 : 0 < m := by linarith
  have h0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm0).ne'
  have h1 : ‖∫ x, g x ∂μ‖ₑ ≤ eLpNorm g (.ofReal m) μ := by
    refine (enorm_integral_le_lintegral_enorm g).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hg]
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.2 hm)
  refine (ENNReal.rpow_le_rpow h1 hm0.le).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hm0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hm0.ne', ENNReal.rpow_one]

private theorem eLpNorm_ofReal {μ : Measure Ω} {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) {m : ℝ} (hm : 1 ≤ m) : eLpNorm g (.ofReal m) μ = (∫⁻ x, ‖g x‖ₑ ^ m ∂μ) ^ (1 / m) := by
  have hm0 : 0 < m := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hm0).ne' ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hm0.le]

end Jensen

variable {M : ObsModel}

/-- `E[·|h_t]` is a contraction of `L^m`. -/
private theorem eLpNorm_etaMean_le (hM : M.IsAdmissible) {t R : ℝ} (ht : M.s₀ < t) (htR : t < R) {h : M.Fld} {Y : M.Fld → ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 (M.etaLaw (.ofReal R) h)) {m : ℝ} (hm : 1 ≤ m) :
    eLpNorm (fun q => ∫ η, Y η ∂M.etaLaw (.ofReal t) q) (.ofReal m) (M.obsLaw t (.ofReal R) h) ≤ eLpNorm Y (.ofReal m) (M.etaLaw (.ofReal R) h) := by
  rw [eLpNorm_ofReal (memLp_etaMean hM ht htR.le hY).aestronglyMeasurable hm, eLpNorm_ofReal hYm.aestronglyMeasurable hm]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine le_trans (lintegral_mono fun q => ?_) (obsIntegralTowerSites hM h hM.s₀_pos ht.le htR.le (hYm.enorm.pow_const m)).le
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal t) q
  exact enorm_integral_rpow_le hYm.aestronglyMeasurable hm

/-- `⟨b, D_{t,R}b⟩ ≤ d_t |b|²`. -/
private theorem window_form_le (hM : M.IsAdmissible) {t R : ℝ} (ht : 0 < t) (htR : t ≤ R) (b : M.Fld) : b ⬝ᵥ (M.window t (.ofReal R) *ᵥ b) ≤ M.d t * sqNorm b := by
  have hd : 0 ≤ M.d t := Mobility.cutMass_nonneg (by linarith [hM.ε_le]) ht
  have h1 := (Matrix.le_iff.1 (obsWindowBounds M hM (t / 2) t (.ofReal R) (by positivity) (by linarith) (ENNReal.ofReal_le_ofReal htR)).2.1).dotProduct_mulVec_nonneg b
  have h2 := (Matrix.le_iff.1 (Mobility.smoothMatrix_le_one (N := M.N) t)).dotProduct_mulVec_nonneg b
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h1 h2
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  rw [Matrix.one_mulVec] at h2
  have e : sqNorm b = b ⬝ᵥ b := Finset.sum_congr rfl fun x _ => sq (b x)
  rw [e]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hd)

/-- The norm of `⟨b, h_t-h-D_{t,R}m_t(h_t)⟩ = E[⟨b,ζ_t⟩|h_t]`. -/
private theorem eLpNorm_noise_le (hM : M.IsAdmissible) {t R : ℝ} (ht : M.s₀ < t) (htR : t < R) (h b : M.Fld) {m : ℝ} (hm : 1 ≤ m) :
    eLpNorm (fun q => b ⬝ᵥ (q - h - M.window t (.ofReal R) *ᵥ M.mean (.ofReal t) q)) (.ofReal m) (M.obsLaw t (.ofReal R) h) ≤ .ofReal (expMoment m * √(M.d t * sqNorm b)) := by
  have ht0 := hM.s₀_pos.trans ht
  have hle : ENNReal.ofReal t ≤ .ofReal R := ENNReal.ofReal_le_ofReal htR.le
  have hD : (M.window t (.ofReal R)).PosSemidef := ObsLaws.posSemidef_window (N := M.N) hM.ε_nonneg hM.ε_le ht0 hle
  have hg := gauss_norm hD b hm
  have hm1 : Measurable fun z : M.Fld => b ⬝ᵥ z := by
    unfold dotProduct
    fun_prop
  refine le_trans ?_ (hg.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (window_form_le hM ht0 htR.le b)) (zero_le_one.trans (one_le_expMoment m)))))
  set D : M.Mat := M.window t (.ofReal R) with hDd
  rw [eLpNorm_ofReal (memLp_noise hM ht htR h h b D).aestronglyMeasurable hm, eLpNorm_ofReal hm1.aestronglyMeasurable hm]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  let G : M.Fld × M.Fld → ℝ≥0∞ := fun p => ‖b ⬝ᵥ (p.2 - h - D *ᵥ p.1)‖ₑ ^ m
  have hG : Measurable G := by
    have h1 : Measurable fun p : M.Fld × M.Fld => b ⬝ᵥ (p.2 - h - D *ᵥ p.1) := hm1.comp (by fun_prop)
    exact h1.enorm.pow_const m
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal R) h
  have e1 : ∫⁻ z, ‖b ⬝ᵥ z‖ₑ ^ m ∂centredGaussian D = ∫⁻ p, G p ∂M.pairLaw t (.ofReal R) h := by
    have hΨ : Measurable fun p : M.Fld × M.Fld => (p.1, h + D *ᵥ p.1 + p.2) := by fun_prop
    have h1 : M.pairLaw t (.ofReal R) h = ((M.spinLaw (.ofReal R) h).prod (centredGaussian D)).map fun p => (p.1, h + D *ᵥ p.1 + p.2) := rfl
    have hν := ObsEnergy.isGaussian_centredGaussian D
    rw [h1, lintegral_map hG hΨ, lintegral_prod (fun p : M.Fld × M.Fld => G (p.1, h + D *ᵥ p.1 + p.2)) (hG.comp hΨ).aemeasurable]
    have e2 (φ z : M.Fld) : G (φ, h + D *ᵥ φ + z) = ‖b ⬝ᵥ z‖ₑ ^ m := by
      have h2 : h + D *ᵥ φ + z - h - D *ᵥ φ = z := by abel
      simp only [G, h2]
    simp only [e2, lintegral_const, measure_univ, mul_one]
  obtain ⟨-, -, -, -, hK, hbind⟩ := observationTower M hM (.ofReal R) h (isChainBase_ofReal (ht0.trans htR) h) t ht0 hle
  have hS (q : M.Fld) := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal t) q
  let ν : Kernel M.Fld M.Fld := ⟨fun q => M.spinLaw (.ofReal t) q, hK⟩
  have hν : IsMarkovKernel ν := ⟨hS⟩
  have hK' : Measurable fun q : M.Fld => (M.spinLaw (.ofReal t) q).map fun φ => (φ, q) := by
    have e2 : (fun q : M.Fld => (M.spinLaw (.ofReal t) q).map fun φ => (φ, q)) = ⇑(ν ×ₖ (Kernel.id : Kernel M.Fld M.Fld)) := funext fun q => by
      rw [Kernel.prod_apply, Kernel.id_apply, Measure.prod_dirac]
      rfl
    rw [e2]
    exact Kernel.measurable _
  rw [e1, hbind, Measure.lintegral_bind hK'.aemeasurable hG.aemeasurable]
  refine lintegral_mono fun q => ?_
  have hq := hS q
  rw [lintegral_map hG (by fun_prop)]
  have hs2 (y : TorusSite M.N) : Integrable (fun φ : M.Fld => φ y) (M.spinLaw (.ofReal t) q) := (NaturalSize.integrable_spin hM _ q y).integrable one_le_two
  have hf : Measurable fun φ : M.Fld => b ⬝ᵥ (q - h - D *ᵥ φ) := hm1.comp (by fun_prop)
  have e3 : b ⬝ᵥ (q - h - D *ᵥ M.mean (.ofReal t) q) = ∫ φ, b ⬝ᵥ (q - h - D *ᵥ φ) ∂M.spinLaw (.ofReal t) q := by
    have e6 (φ : M.Fld) : b ⬝ᵥ (D *ᵥ φ) = ∑ y, (Dᵀ *ᵥ b) y * φ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rfl
    simp only [dotProduct_sub b (q - h), e6]
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun y _ => (hs2 y).const_mul _), integral_const, probReal_univ, one_smul, integral_finsetSum _ fun y _ => (hs2 y).const_mul _]
    simp only [integral_const_mul]
    rfl
  change ‖b ⬝ᵥ (q - h - D *ᵥ M.mean (.ofReal t) q)‖ₑ ^ m ≤ _
  rw [e3]
  exact enorm_integral_rpow_le hf.aestronglyMeasurable hm

/-- **The norm of `f_t(h_t)`.** -/
theorem eLpNorm_fmn_le (hM : M.IsAdmissible) {t R : ℝ} (ht : M.s₀ < t) (htR : t < R) {h : M.Fld} {Y : M.Fld → ℝ} (hYm : Measurable Y) (hY : MemLp Y 2 (M.etaLaw (.ofReal R) h)) (A : ℝ) (b : M.Fld)
    {m : ℝ} (hm : 1 ≤ m) : eLpNorm (fmn M Y A R h b t) (.ofReal m) (M.obsLaw t (.ofReal R) h) ≤ eLpNorm Y (.ofReal m) (M.etaLaw (.ofReal R) h) + .ofReal (|A| * (expMoment m * √(M.d t * sqNorm b))) := by
  refine (eLpNorm_sub_le (ENNReal.one_le_ofReal.2 hm)).trans (add_le_add (eLpNorm_etaMean_le hM ht htR hYm hY hm) ?_)
  have h1 : (fun q => A * (b ⬝ᵥ (q - h - M.window t (.ofReal R) *ᵥ M.mean (.ofReal t) q))) = A • fun q => b ⬝ᵥ (q - h - M.window t (.ofReal R) *ᵥ M.mean (.ofReal t) q) := rfl
  rw [h1, eLpNorm_const_smul, ENNReal.ofReal_mul (abs_nonneg A), Real.enorm_eq_ofReal_abs]
  exact mul_le_mul_right (eLpNorm_noise_le hM ht htR h b hm) _

end Phi44Eps.Proofs.LongLengths
