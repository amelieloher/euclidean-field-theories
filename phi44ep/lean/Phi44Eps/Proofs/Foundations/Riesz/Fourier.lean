module

public import Phi44Eps.Statements.Foundations.P1a.Kernels
import Phi44Eps.Proofs.Foundations.Riesz.Heat
import Phi44Eps.Proofs.Foundations.Riesz.HeatForm
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The Fourier transform of the Riesz kernel

The target is `rieszKernelFourier` (paper, line 3867). Multiply the identity `Riesz.integral_heatForm` by `t^{α/2-1}` and integrate over `t`. On the side of the positions the
triple integral converges absolutely because `|x|^{α-3}` is locally integrable. On the Fourier side it converges for `f = q`, where the integrand is nonnegative and its
integral is the one on the other side; the general case follows from `2|f̂ conj (q̂)| ≤ |f̂|² + |q̂|²`. The theorem of Plancherel is not used.
-/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace Phi44Eps.Proofs

namespace Riesz

/-- `f(x)|x-y|^{α-3}q(y)` is integrable for `α > 0`. -/
private theorem integrable_norm_rpow {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) {a : ℝ} (ha : 0 < a) :
    Integrable fun z : Space × Space => f z.1 * ‖z.1 - z.2‖ ^ (a - 3) * q z.2 := by
  obtain ⟨R₁, h₁⟩ := (IsCompact.isBounded hf.2).subset_closedBall (0 : Space)
  obtain ⟨R₂, h₂⟩ := (IsCompact.isBounded hq.2).subset_closedBall (0 : Space)
  obtain ⟨M, hM⟩ := hf.2.exists_bound_of_continuous hf.1
  have hg : IntegrableOn (fun u : Space => ‖u‖ ^ (a - 3)) (Metric.ball 0 (R₁ + R₂ + 1)) := by
    refine (integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => y ^ (a - 3))).2 ?_
    have h : IntegrableOn (fun y : ℝ => y ^ (a - 1)) (Ioo 0 (R₁ + R₂ + 1)) := by
      rcases le_or_gt (R₁ + R₂ + 1) 0 with h0 | h0
      · rw [Ioo_eq_empty (not_lt.2 h0)]
        exact integrableOn_empty
      · exact (intervalIntegral.integrableOn_Ioo_rpow_iff h0).2 (by linarith)
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioo
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add hy.1]
    congr 1
    push_cast
    ring
  have hc := (integrable_of_isCc hq).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) ((integrable_indicator_iff measurableSet_ball).2 hg)
  refine (hc.bdd_mul (c := M) (hf.1.comp continuous_fst).aestronglyMeasurable (Filter.Eventually.of_forall fun z => hM z.1)).congr
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.mul_apply']
  by_cases hf0 : f z.1 = 0
  · simp [hf0]
  by_cases hq0 : q z.2 = 0
  · simp [hq0]
  have h3 := h₁ (subset_tsupport f hf0)
  have h4 := h₂ (subset_tsupport q hq0)
  rw [mem_closedBall_zero_iff] at h3 h4
  have h5 : z.1 - z.2 ∈ Metric.ball (0 : Space) (R₁ + R₂ + 1) := by
    rw [mem_ball_zero_iff]
    linarith [norm_sub_le z.1 z.2]
  rw [indicator_of_mem h5]
  ring

/-- The first assertion of the target. -/
private theorem integrable_rieszKernel {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable fun z : Space × Space => f z.1 * rieszKernel ε (z.1 - z.2) * q z.2 := by
  refine ((integrable_norm_rpow hf hq (a := alphaExp ε) (by unfold alphaExp; linarith)).const_mul
    (Real.Gamma ((3 - alphaExp ε) / 2) / (2 ^ alphaExp ε * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (alphaExp ε / 2)))).congr
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [rieszKernel]
  ring

/-- Two points of `ℝ³` are almost surely different. -/
private theorem ae_sub_ne_zero : ∀ᵐ z : Space × Space, z.1 - z.2 ≠ 0 :=
  (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure Space) volume).ae (compl_mem_ae_iff.2 (measure_singleton (0 : Space)))

/-- The integrand on the side of the positions. -/
private noncomputable def posInt (ε : ℝ) (f q : Space → ℝ) (p : ℝ × (Space × Space)) : ℝ :=
  p.1 ^ (alphaExp ε / 2 - 1) *
    (f p.2.1 * ((4 * Real.pi * p.1) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖p.2.1 - p.2.2‖ ^ 2 / (4 * p.1)))) * q p.2.2)

private theorem posInt_eq (ε : ℝ) (f q : Space → ℝ) (t : ℝ) (z : Space × Space) :
    posInt ε f q (t, z) = f z.1 * q z.2 *
      (t ^ (alphaExp ε / 2 - 1) * ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z.1 - z.2‖ ^ 2 / (4 * t))))) := by
  simp only [posInt]
  ring

private theorem gamma_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < Real.Gamma (alphaExp ε / 2) :=
  Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)

/-- The integral over the heat times on the side of the positions. -/
private theorem integral_posInt {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (f q : Space → ℝ) {z : Space × Space} (hz : z.1 - z.2 ≠ 0) :
    ∫ t in Ioi (0 : ℝ), posInt ε f q (t, z) = Real.Gamma (alphaExp ε / 2) * (f z.1 * rieszKernel ε (z.1 - z.2) * q z.2) := by
  have hG := (gamma_pos h0).ne'
  simp only [posInt_eq]
  rw [integral_const_mul, (rieszKernelHeat ε h0 h1 _ hz).2]
  field_simp

private theorem integrable_posInt {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) :
    Integrable (posInt ε f q) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hfm := hf.1.measurable
  have hqm := hq.1.measurable
  have hm : Measurable (posInt ε f q) := by unfold posInt; fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_sub_ne_zero] with z hz
    simp only [posInt_eq]
    exact Integrable.const_mul (rieszKernelHeat ε h0 h1 _ hz).1 _
  · refine ((integrable_rieszKernel hf hq h0).norm.const_mul (Real.Gamma (alphaExp ε / 2))).congr ?_
    filter_upwards [ae_sub_ne_zero] with z hz
    have hK : 0 ≤ rieszKernel ε (z.1 - z.2) := by
      have : 0 < Real.Gamma ((3 - alphaExp ε) / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)
      have := gamma_pos h0
      unfold rieszKernel
      positivity
    have h2 := integral_posInt h0 h1 (fun x => ‖f x‖) (fun x => ‖q x‖) hz
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hK, ← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    have hp := Real.pi_pos
    simp only [posInt_eq]
    rw [norm_mul (f z.1 * q z.2), norm_mul (f z.1), Real.norm_of_nonneg (r := t ^ (alphaExp ε / 2 - 1) * _) (by positivity)]

/-- The integrand on the Fourier side. -/
private noncomputable def freqInt (ε : ℝ) (f q : Space → ℝ) (p : ℝ × Space) : ℝ :=
  p.1 ^ (alphaExp ε / 2 - 1) * (Real.exp (-(4 * Real.pi ^ 2 * p.1 * ‖p.2‖ ^ 2)) * (fourierProd f q p.2).re)

private theorem measurable_freqInt (ε : ℝ) {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) : Measurable (freqInt ε f q) := by
  have h : Measurable fun ξ => (fourierProd f q ξ).re := (Complex.continuous_re.comp (continuous_fourierProd hf hq)).measurable
  have h' : Measurable fun p : ℝ × Space => (fourierProd f q p.2).re := h.comp measurable_snd
  unfold freqInt
  fun_prop

/-- For each heat time the two sides agree. -/
private theorem integral_freqInt_eq (ε : ℝ) {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) {t : ℝ} (ht : 0 < t) :
    ∫ z, posInt ε f q (t, z) = ∫ ξ, freqInt ε f q (t, ξ) := by
  simp only [posInt, freqInt]
  rw [integral_const_mul, integral_const_mul, integral_heatForm hf hq ht]

private theorem fourierProd_self_re (f : Space → ℝ) (ξ : Space) : (fourierProd f f ξ).re = ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2 := by
  rw [fourierProd, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem integrable_freqInt_self {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {f : Space → ℝ} (hf : IsCc f) :
    Integrable (freqInt ε f f) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  refine (integrable_prod_iff (measurable_freqInt ε hf hf).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [freqInt]
    exact (integrable_gauss_fourierProd hf hf ht).const_mul _
  · refine (integrable_posInt h0 h1 hf hf).integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [integral_freqInt_eq ε hf hf ht]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => (Real.norm_of_nonneg ?_).symm)
    simp only [freqInt, fourierProd_self_re]
    positivity

private theorem integrable_freqInt {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {f q : Space → ℝ} (hf : IsCc f) (hq : IsCc q) :
    Integrable (freqInt ε f q) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  refine ((integrable_freqInt_self h0 h1 hf).add (integrable_freqInt_self h0 h1 hq)).mono' (measurable_freqInt ε hf hq).aestronglyMeasurable ?_
  have hpos : ∀ᵐ p : ℝ × Space ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with p hp
  have h2 : |(fourierProd f q p.2).re| ≤ (fourierProd f f p.2).re + (fourierProd q q p.2).re := by
    rw [fourierProd_self_re, fourierProd_self_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [fourierProd, norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖𝓕 (fun x => (f x : ℂ)) p.2‖ - ‖𝓕 (fun x => (q x : ℂ)) p.2‖), sq_nonneg ‖𝓕 (fun x => (f x : ℂ)) p.2‖,
      sq_nonneg ‖𝓕 (fun x => (q x : ℂ)) p.2‖]
  simp only [freqInt, Pi.add_apply]
  rw [← mul_add, ← mul_add, norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_eq_abs]
  gcongr

/-- The integral over the heat times on the Fourier side. -/
private theorem integral_freqInt {ε : ℝ} (h0 : 0 ≤ ε) (f q : Space → ℝ) {ξ : Space} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), freqInt ε f q (t, ξ) =
      Real.Gamma (alphaExp ε / 2) * ((2 * Real.pi * ‖ξ‖) ^ (-alphaExp ε) * (fourierProd f q ξ).re) := by
  have hp := Real.pi_pos
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h1 : ∀ t : ℝ, freqInt ε f q (t, ξ) =
      t ^ (alphaExp ε / 2 - 1) * Real.exp (-((2 * Real.pi * ‖ξ‖) ^ 2 * t)) * (fourierProd f q ξ).re := by
    intro t
    simp only [freqInt]
    rw [show 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 = (2 * Real.pi * ‖ξ‖) ^ 2 * t by ring]
    ring
  simp only [h1]
  rw [integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi (by unfold alphaExp; linarith) (by positivity)]
  have h2 : (1 / (2 * Real.pi * ‖ξ‖) ^ 2) ^ (alphaExp ε / 2) = (2 * Real.pi * ‖ξ‖) ^ (-alphaExp ε) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [h2]
  ring

end Riesz

open Riesz in
theorem rieszKernelFourier : RieszKernelFourier.Stmt := by
  intro ε h0 h1 f q hf hq
  have hG := (gamma_pos h0).ne'
  have hne : ∀ᵐ ξ : Space, ξ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : Space))
  have hF := integrable_freqInt h0 h1 hf hq
  have hP := integrable_posInt h0 h1 hf hq
  have hfreq : (fun ξ => ∫ t in Ioi (0 : ℝ), freqInt ε f q (t, ξ)) =ᵐ[volume]
      fun ξ => Real.Gamma (alphaExp ε / 2) * ((2 * Real.pi * ‖ξ‖) ^ (-alphaExp ε) * (fourierProd f q ξ).re) := by
    filter_upwards [hne] with ξ hξ using integral_freqInt h0 f q hξ
  have hpos : (fun z => ∫ t in Ioi (0 : ℝ), posInt ε f q (t, z)) =ᵐ[volume]
      fun z => Real.Gamma (alphaExp ε / 2) * (f z.1 * rieszKernel ε (z.1 - z.2) * q z.2) := by
    filter_upwards [ae_sub_ne_zero] with z hz using integral_posInt h0 h1 f q hz
  refine ⟨integrable_rieszKernel hf hq h0, ?_, ?_⟩
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hG) _).1 (hF.integral_prod_right.congr hfreq)
  · refine mul_left_cancel₀ hG ?_
    calc Real.Gamma (alphaExp ε / 2) * rieszForm ε f q
        = ∫ z, ∫ t in Ioi (0 : ℝ), posInt ε f q (t, z) := by rw [rieszForm, ← integral_const_mul, integral_congr_ae hpos]
      _ = ∫ t in Ioi (0 : ℝ), ∫ z, posInt ε f q (t, z) := by rw [← integral_prod_symm _ hP, integral_prod _ hP]
      _ = ∫ t in Ioi (0 : ℝ), ∫ ξ, freqInt ε f q (t, ξ) := setIntegral_congr_fun measurableSet_Ioi fun t ht => integral_freqInt_eq ε hf hq ht
      _ = ∫ ξ, ∫ t in Ioi (0 : ℝ), freqInt ε f q (t, ξ) := by rw [← integral_prod_symm _ hF, integral_prod _ hF]
      _ = _ := by rw [integral_congr_ae hfreq, integral_const_mul]; rfl

end Phi44Eps.Proofs
