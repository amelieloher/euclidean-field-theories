module

public import Phi44.Defs.P1.Continuum
public import Phi44.Proofs.P1.W2.Window
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The restriction estimate for the negative Sobolev norm, paper line 3368. -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)

@[expose] def traceTestSchwartz {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) : 𝓢(E, ℂ) :=
  ((u.hasCompactSupport.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ))).comp_left
      (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (u.contDiff.comp (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 4 => ℝ)).contDiff))

theorem traceTestSchwartz_apply {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) (x : E) :
    traceTestSchwartz u x = (u (ofLp x) : ℂ) := rfl

private theorem angular_testFourier {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) (ξ : E) :
    (𝓕 (traceTestSchwartz u)) ξ = fourierR4 u (ofLp ((2 * Real.pi) • ξ)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', fourierR4]
  rw [← (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  rw [traceTestSchwartz_apply]
  have hdot : ⟪x, ξ⟫ = ∑ i : Fin 4, ξ i * x i := by simp [PiLp.inner_apply]
  have hd : (∑ i : Fin 4, ((2 * Real.pi) • ξ : E) i * x i) = 2 * Real.pi * ⟪x, ξ⟫ := by
    rw [hdot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  simp only [fourierIntegrand, smul_eq_mul, hd]
  push_cast
  ring_nf

theorem lintegral_angular_scale (f : E → ℝ≥0∞) :
    (∫⁻ ξ : E, f ((2 * Real.pi) • ξ)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) * ∫⁻ p, f p := by
  have hp : 0 < 2 * Real.pi := by positivity
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero _ hp.ne').toMeasurableEquiv
  change (∫⁻ ξ, f (e ξ)) = _
  rw [← lintegral_map_equiv f e]
  change (∫⁻ ξ, f ξ ∂Measure.map (fun x : E => (2 * Real.pi) • x) volume) = _
  rw [Measure.map_addHaar_smul volume hp.ne', finrank_euclideanSpace_fin,
    lintegral_smul_measure, abs_of_nonneg (by positivity), ← inv_pow, smul_eq_mul]

theorem angular_testNorm {Q : Set (Fin 4 → ℝ)} (s : ℝ) (u : TestFn Q) :
    (∫⁻ ξ : E, windowWeight s ((2 * Real.pi) • ξ) * ‖(𝓕 (traceTestSchwartz u)) ξ‖ₑ ^ 2) =
      sobolevNorm s u ^ 2 := by
  have hn (p : E) : ‖p‖ = euclidNorm (ofLp p) := by
    rw [EuclideanSpace.norm_eq, euclidNorm]
    simp only [Real.norm_eq_abs, sq_abs]
  simp_rw [angular_testFourier, windowWeight, hn]
  let F (p : Fin 4 → ℝ) := ENNReal.ofReal ((1 + euclidNorm p ^ 2) ^ s) * ‖fourierR4 u p‖ₑ ^ 2
  change (∫⁻ ξ : E, F (ofLp ((2 * Real.pi) • ξ))) = _
  have h := lintegral_angular_scale (F ∘ ofLp)
  simp only [Function.comp_apply] at h
  rw [h, (PiLp.volume_preserving_ofLp (Fin 4)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding F]
  rw [sobolevNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rfl

theorem paired_fourier {U : E → ℂ} (hU : Integrable U) (v : 𝓢(E, ℂ)) :
    (∫ x, U x * v x) = ∫ ξ, (𝓕 U) (-ξ) * (𝓕 v) ξ := by
  let V : 𝓢(E, ℂ) := 𝓕 v
  have hc : Continuous (fun p : E × E => (-(innerₗ E)) p.1 p.2) :=
    continuous_inner.neg
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ E)) (ν := (volume : Measure E)) Real.continuous_fourierChar hc hU V.integrable
  have he : (-(innerₗ E)).flip = -(innerₗ E) := by
    ext x y
    change -⟪y, x⟫ = -⟪x, y⟫
    rw [real_inner_comm y x]
  rw [he] at h
  change (∫ ξ, (𝓕⁻ U) ξ * V ξ) = (∫ x, U x * (𝓕⁻ (⇑V)) x) at h
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at h
  simpa only [Real.fourierInv_eq_fourier_neg, V] using h.symm

private theorem weightedIntegralSq {U V : E → ℂ} (hU : Measurable U) (hV : Measurable V) (s : ℝ) :
    ‖∫ ξ, U ξ * V ξ‖ₑ ^ 2 ≤
      (∫⁻ ξ, windowWeight (-s) ((2 * Real.pi) • ξ) * ‖U ξ‖ₑ ^ 2) *
        (∫⁻ ξ, windowWeight s ((2 * Real.pi) • ξ) * ‖V ξ‖ₑ ^ 2) := by
  let W (a : ℝ) (ξ : E) : ℝ := (1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ a
  let A (ξ : E) := ENNReal.ofReal (W (-s / 2) ξ) * ‖U ξ‖ₑ
  let B (ξ : E) := ENNReal.ofReal (W (s / 2) ξ) * ‖V ξ‖ₑ
  have hm (a : ℝ) : Measurable (W a) := by unfold W; fun_prop
  have hA : Measurable A := ((hm _).ennreal_ofReal).mul hU.enorm
  have hB : Measurable B := ((hm _).ennreal_ofReal).mul hV.enorm
  have hmul (ξ : E) : ‖U ξ * V ξ‖ₑ = A ξ * B ξ := by
    rw [enorm_mul]
    unfold A B
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by dsimp [W]; positivity)]
    dsimp only [W]
    rw [← Real.rpow_add (by positivity), show -s / 2 + s / 2 = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := (enorm_integral_le_lintegral_enorm (fun ξ => U ξ * V ξ)).trans
    (by simpa only [hmul, Pi.mul_apply] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E) hp hA.aemeasurable hB.aemeasurable)
  have he (r : ℝ) (ξ : E) :
      ENNReal.ofReal (W (r / 2) ξ) ^ (2 : ℝ) = windowWeight r ((2 * Real.pi) • ξ) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by dsimp [W]; positivity)]
    dsimp only [W]
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), windowWeight]
  have he' (v : ℝ≥0∞) : (v ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = v := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hh := pow_le_pow_left' h 2
  simp only [mul_pow, he'] at hh
  simp only [A, B, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), he,
    ENNReal.rpow_two] at hh
  exact hh

/-- Pairing an integrable localized field with a test function costs at
most the angular weighted Fourier energy times the test's Sobolev norm. -/
theorem fourierTracePairing {Q : Set (Fin 4 → ℝ)} {U : E → ℂ} (hU : Integrable U)
    (s : ℝ) (u : TestFn Q) :
    ‖∫ x, U x * (u (ofLp x) : ℂ)‖ₑ ^ 2 ≤
      (ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) * ∫⁻ q, windowWeight (-s) q *
        ‖(𝓕 U) ((2 * Real.pi)⁻¹ • q)‖ₑ ^ 2) * sobolevNorm s u ^ 2 := by
  let v := traceTestSchwartz u
  change ‖∫ x, U x * v x‖ₑ ^ 2 ≤ _
  rw [paired_fourier hU v]
  have hcont : Continuous (𝓕 U) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hU
  refine (weightedIntegralSq (hcont.measurable.comp measurable_neg)
    (𝓕 v).continuous.measurable s).trans_eq ?_
  rw [angular_testNorm]
  congr 1
  let G (ξ : E) := windowWeight (-s) ((2 * Real.pi) • ξ) * ‖(𝓕 U) ξ‖ₑ ^ 2
  have hneg : (∫⁻ ξ, G (-ξ)) = ∫⁻ ξ, G ξ :=
    (Measure.measurePreserving_neg (volume : Measure E)).lintegral_comp_emb
      (Homeomorph.neg E).measurableEmbedding G
  have he (ξ : E) :
      windowWeight (-s) ((2 * Real.pi) • ξ) * ‖(𝓕 U) (-ξ)‖ₑ ^ 2 = G (-ξ) := by
    simp only [G, windowWeight, smul_neg, norm_neg]
  change (∫⁻ ξ : E, windowWeight (-s) ((2 * Real.pi) • ξ) * ‖(𝓕 U) (-ξ)‖ₑ ^ 2) = _
  simp_rw [he]
  rw [hneg]
  let H (q : E) := windowWeight (-s) q * ‖(𝓕 U) ((2 * Real.pi)⁻¹ • q)‖ₑ ^ 2
  have hh (ξ : E) : G ξ = H ((2 * Real.pi) • ξ) := by
    simp only [G, H, smul_smul, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
  simp_rw [hh]
  exact lintegral_angular_scale H

/-- The real multiplier giving weighted Fourier coordinates. -/
@[expose] def traceWeight (s : ℝ) (ξ : E) : ℝ :=
  (1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ (s / 2)

private theorem traceWeight_growth (s : ℝ) :
    (fun ξ => (traceWeight s ξ : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2)).comp
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)

private def weightedSchwartz (s : ℝ) (u : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ => (traceWeight s ξ : ℂ)) (𝓕 u)

private theorem weightedSchwartz_apply (s : ℝ) (u : 𝓢(E, ℂ)) (ξ : E) :
    weightedSchwartz s u ξ = (traceWeight s ξ : ℂ) * (𝓕 u) ξ :=
  SchwartzMap.smulLeftCLM_apply_apply (traceWeight_growth s) (𝓕 u) ξ

/-- Linear map sending a test function to its weighted Fourier coordinates. -/
def traceTestFrequency (s : ℝ) (Q : Set (Fin 4 → ℝ)) : TestFn Q →ₗ[ℝ] Lp ℂ 2 (volume : Measure E) where
  toFun u := (weightedSchwartz s (traceTestSchwartz u)).toLp 2 volume
  map_add' u v := by
    have h : traceTestSchwartz (u + v) = traceTestSchwartz u + traceTestSchwartz v := by
      ext x
      simp [traceTestSchwartz_apply]
    change (weightedSchwartz s (traceTestSchwartz (u + v))).toLp 2 volume = _
    rw [h]
    unfold weightedSchwartz
    change SchwartzMap.toLpCLM ℂ ℂ 2 volume
      (SchwartzMap.smulLeftCLM ℂ _ (fourierCLM ℂ 𝓢(E, ℂ) (traceTestSchwartz u + traceTestSchwartz v))) = _
    rw [map_add, map_add, map_add]
    rfl
  map_smul' c u := by
    have h : traceTestSchwartz (c • u) = (c : ℂ) • traceTestSchwartz u := by
      ext x
      simp [traceTestSchwartz_apply, smul_eq_mul]
    change (weightedSchwartz s (traceTestSchwartz (c • u))).toLp 2 volume = _
    rw [h]
    unfold weightedSchwartz
    change SchwartzMap.toLpCLM ℂ ℂ 2 volume
      (SchwartzMap.smulLeftCLM ℂ _ (fourierCLM ℂ 𝓢(E, ℂ) ((c : ℂ) • traceTestSchwartz u))) = _
    rw [map_smul, map_smul, map_smul]
    rfl

theorem traceTestFrequency_ae (s : ℝ) {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) :
    ⇑(traceTestFrequency s Q u) =ᵐ[volume]
      fun ξ => (traceWeight s ξ : ℂ) * fourierR4 u (ofLp ((2 * Real.pi) • ξ)) := by
  refine (SchwartzMap.coeFn_toLp (weightedSchwartz s (traceTestSchwartz u)) 2 volume).mono fun ξ hξ => ?_
  change (weightedSchwartz s (traceTestSchwartz u)).toLp 2 volume ξ = _
  rw [hξ, weightedSchwartz_apply, angular_testFourier]

theorem traceTestFrequency_norm (s : ℝ) {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) :
    ‖traceTestFrequency s Q u‖ₑ = sobolevNorm s u := by
  have he (ξ : E) : (traceWeight s ξ) ^ 2 = (1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ s := by
    rw [traceWeight, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    norm_num
  have hn : ‖traceTestFrequency s Q u‖ₑ ^ 2 = sobolevNorm s u ^ 2 := by
    rw [← angular_testNorm, Lp.enorm_def]
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
      (Lp.aestronglyMeasurable (traceTestFrequency s Q u))
    norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h
    change _ ^ ((2 : ℕ) : ℝ) = ∫⁻ ξ, ‖traceTestFrequency s Q u ξ‖ₑ ^ ((2 : ℕ) : ℝ) at h
    rw [← ENNReal.rpow_natCast, h]
    simp only [ENNReal.rpow_natCast]
    apply lintegral_congr_ae
    filter_upwards [traceTestFrequency_ae s u] with ξ hξ
    rw [hξ, ← angular_testFourier, enorm_mul, mul_pow, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (by unfold traceWeight; positivity),
      ← ENNReal.ofReal_pow (by unfold traceWeight; positivity), he, windowWeight]
  have he' (z : ℝ≥0∞) : (z ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h := congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) hn
  exact (he' _).symm.trans (h.trans (he' _))

/-- Fourier pairing against a smooth compactly supported test. -/
theorem paired_testFourier {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) {U : E → ℂ} (hU : Integrable U) :
    (∫ x, U x * (u (ofLp x) : ℂ)) =
      ∫ ξ, (𝓕 U) (-ξ) * fourierR4 u (ofLp ((2 * Real.pi) • ξ)) := by
  simp_rw [← angular_testFourier]
  exact paired_fourier hU (traceTestSchwartz u)

end Phi44.Proofs.W2
