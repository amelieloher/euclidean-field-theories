module

public import Phi44.Proofs.P1.OU.FrequencyBump
public import Phi44.Proofs.P1.OU.SpectralHeatMildEnergy
import Phi44.Proofs.P1.OU.CompactSchwartzFamily
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Removing a shrinking neighborhood of frequency zero

The residual is the inverse Fourier transform of a compactly
supported rescaled family. Rescaling back keeps its spatial L¹ norm
bounded and sends its spatial supremum to zero.
-/

open Filter MeasureTheory Set Topology Metric
open scoped FourierTransform ContDiff ComplexConjugate

namespace Phi44.Proofs

/-- The real part of an inverse Fourier transform is continuous on
the real Schwartz space. -/
@[expose] public noncomputable def ouRealInverseSpectrum : SchwartzMap Space ℂ →L[ℝ] SchwartzTestFn :=
  (SchwartzMap.postcompCLM Complex.reCLM).comp (FourierTransform.fourierInvCLM ℝ _)

/-- The real inverse transform inverts a Hermitian spectrum. -/
public theorem ou_real_inverse_spectrum_fourier (F : SchwartzMap Space ℂ)
    (hF : ∀ p : Space, F (-p) = conj (F p)) :
    ouRealSchwartzFourier (ouRealInverseSpectrum F) = F := by
  have he : (ouRealInverseSpectrum F).postcompCLM Complex.ofRealCLM = 𝓕⁻ F := by
    ext x
    change (((𝓕⁻ F) x).re : ℂ) = (𝓕⁻ F) x
    exact Complex.ext rfl (ou_hermitian_fourier_inv_real F hF x).symm
  change 𝓕 ((ouRealInverseSpectrum F).postcompCLM Complex.ofRealCLM) = F
  rw [he, FourierTransform.fourier_fourierInv_eq]

/-- Every frequency cutoff of a real test's spectrum is Hermitian. -/
public theorem ou_cutoff_spectrum_hermitian (r : ℝ) (f : SchwartzTestFn) (p : Space) :
    ouCutoffSpectrum r (ouRealSchwartzFourier f) (-p) =
      conj (ouCutoffSpectrum r (ouRealSchwartzFourier f) p) := by
  simp only [ou_cutoff_spectrum_apply, smul_neg, ouFrequencyBump.neg, Complex.real_smul, map_mul, Complex.conj_ofReal]
  congr 1
  exact ou_real_test_fourier_hermitian f p

/-- The low-frequency residual of a real test. -/
@[expose] public noncomputable def ouLowFrequencyResidual (r : ℝ) (f : SchwartzTestFn) : SchwartzTestFn :=
  ouRealInverseSpectrum (ouCutoffSpectrum r⁻¹ (ouRealSchwartzFourier f))

/-- The residual has exactly the desired cutoff Fourier multiplier. -/
public theorem ou_low_frequency_spectral (r : ℝ) (f : SchwartzTestFn) :
    ouRealSchwartzFourier (ouLowFrequencyResidual r f) =
      ouCutoffSpectrum r⁻¹ (ouRealSchwartzFourier f) :=
  ou_real_inverse_spectrum_fourier _ (ou_cutoff_spectrum_hermitian r⁻¹ f)

private noncomputable def ouBumpFamily (F : SchwartzMap Space ℂ) (r : ℝ) : SchwartzMap Space ℂ :=
  have hC : HasCompactSupport (fun p : Space => ouFrequencyBump p • F (r • p)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2)
    intro p hp
    have hh : ouFrequencyBump p ≠ 0 := left_ne_zero_of_smul hp
    have hm : p ∈ Function.support (ouFrequencyBump : Space → ℝ) := hh
    rw [ouFrequencyBump.support_eq] at hm
    exact ball_subset_closedBall hm
  hC.toSchwartzMap (ouFrequencyBump.contDiff.smul ((F.smooth ⊤).comp (contDiff_id.const_smul r)))

private theorem ou_bump_family_continuous (F : SchwartzMap Space ℂ) : Continuous (ouBumpFamily F) := by
  refine ou_compact_schwartz_family_continuous _ ?_ (closedBall 0 2) (isCompact_closedBall _ _) ?_
  · change ContDiff ℝ ∞ (fun z : ℝ × Space => ouFrequencyBump z.2 • F (z.1 • z.2))
    exact (ouFrequencyBump.contDiff.comp contDiff_snd).smul
      ((F.smooth ⊤).comp (contDiff_fst.smul contDiff_snd))
  · intro r p hp
    change ouFrequencyBump p • F (r • p) = 0
    rw [ouFrequencyBump.zero_of_le_dist (le_of_not_ge (fun hh => hp (Metric.mem_closedBall.mpr hh))), zero_smul]

private theorem ou_inverse_fourier_scale (F G : SchwartzMap Space ℂ) {r : ℝ} (hr : 0 < r)
    (hG : ∀ p, G p = F (r⁻¹ • p)) (x : Space) :
    (𝓕⁻ G) x = (r ^ 4 : ℝ) • (𝓕⁻ F) (r • x) := by
  simp only [SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  let g := fun p : Space => Complex.exp ((↑(2 * Real.pi * inner ℝ p (r • x)) : ℂ) * Complex.I) • F p
  have he (p : Space) :
      Complex.exp ((↑(2 * Real.pi * inner ℝ p x) : ℂ) * Complex.I) • G p = g (r⁻¹ • p) := by
    unfold g
    rw [hG, real_inner_smul_left, real_inner_smul_right]
    congr 4
    field_simp [hr.ne']
  simp_rw [he]
  change (∫ p, g (r⁻¹ • p)) = (r ^ 4 : ℝ) • ∫ p, g p
  rw [Measure.integral_comp_smul_of_nonneg volume g r⁻¹ (hR := inv_nonneg.mpr hr.le),
    finrank_euclideanSpace_fin, inv_pow, inv_inv]

private theorem ou_low_frequency_residual_value {r : ℝ} (hr : 0 < r)
    (f : SchwartzTestFn) (x : Space) :
    ouLowFrequencyResidual r f x = r ^ 4 * ouRealInverseSpectrum (ouBumpFamily (ouRealSchwartzFourier f) r) (r • x) := by
  have hG (p : Space) : ouCutoffSpectrum r⁻¹ (ouRealSchwartzFourier f) p =
      ouBumpFamily (ouRealSchwartzFourier f) r (r⁻¹ • p) := by
    rw [ou_cutoff_spectrum_apply]
    change _ = ouFrequencyBump (r⁻¹ • p) • ouRealSchwartzFourier f (r • (r⁻¹ • p))
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  change ((𝓕⁻ (ouCutoffSpectrum r⁻¹ (ouRealSchwartzFourier f))) x).re =
    r ^ 4 * ((𝓕⁻ (ouBumpFamily (ouRealSchwartzFourier f) r)) (r • x)).re
  rw [ou_inverse_fourier_scale _ _ hr hG, Complex.real_smul, Complex.re_ofReal_mul]

/-- The residual has bounded spatial L¹ norm and vanishing
supremum as the removed frequency ball shrinks. -/
public theorem ou_low_frequency_residual_bounds (f : SchwartzTestFn) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∫ y, |ouLowFrequencyResidual r f y|) ≤ B ∧
        ∀ y, |ouLowFrequencyResidual r f y| ≤ B * r ^ 4 := by
  let G := fun r => ouRealInverseSpectrum (ouBumpFamily (ouRealSchwartzFourier f) r)
  have hc : Continuous G := ouRealInverseSpectrum.continuous.comp (ou_bump_family_continuous _)
  let J := SchwartzMap.toLpCLM ℝ ℝ 1 (volume : Measure Space)
  let T := SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space ℝ
  have hJ (r : ℝ) : ‖J (G r)‖ = ∫ y, |G r y| := by
    rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp, Lp.norm_toLp, toReal_eLpNorm,
      lpNorm_one_eq_integral_norm (G r).continuous.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  let B := max ‖J (G 0)‖ ‖T (G 0)‖ + 1
  have hB : 0 ≤ B := add_nonneg ((norm_nonneg _).trans (le_max_left _ _)) zero_le_one
  have hJb : ∀ᶠ r : ℝ in 𝓝 0, ‖J (G r)‖ < B :=
    (((J.continuous.comp hc).norm).tendsto 0).eventually_lt_const
      ((le_max_left _ _).trans_lt (lt_add_one _))
  have hTb : ∀ᶠ r : ℝ in 𝓝 0, ‖T (G r)‖ < B :=
    (((T.continuous.comp hc).norm).tendsto 0).eventually_lt_const
      ((le_max_right _ _).trans_lt (lt_add_one _))
  refine ⟨B, hB, ?_⟩
  filter_upwards [hJb.filter_mono nhdsWithin_le_nhds, hTb.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hj ht hr
  have hr₀ : 0 < r := hr
  refine ⟨?_, fun y => ?_⟩
  · simp_rw [ou_low_frequency_residual_value hr₀, abs_mul, abs_of_nonneg (pow_nonneg hr₀.le 4)]
    change (∫ y, r ^ 4 * |G r (r • y)|) ≤ B
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun y => |G r y|) r
      (hR := hr₀.le), finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hr₀.ne'), one_mul, ← hJ]
    exact hj.le
  · rw [ou_low_frequency_residual_value hr₀, abs_mul, abs_of_nonneg (pow_nonneg hr₀.le 4), mul_comm B]
    have hh := BoundedContinuousFunction.norm_coe_le_norm (T (G r)) (r • y)
    exact mul_le_mul_of_nonneg_left (hh.trans ht.le) (pow_nonneg hr₀.le 4)

/-- The low-frequency residual still belongs to the original Fourier band. -/
public theorem ou_low_frequency_residual_support (f : SchwartzTestFn) (r : ℝ) {B : ℝ}
    (hs : ∀ q, ouAngularFourier f q ≠ 0 → euclidNorm q ≤ B) :
    ∀ q, ouAngularFourier (ouLowFrequencyResidual r f) q ≠ 0 → euclidNorm q ≤ B := by
  intro q hq
  let p : Space := (2 * Real.pi)⁻¹ • WithLp.toLp 2 q
  change ouRealSchwartzFourier (ouLowFrequencyResidual r f) p ≠ 0 at hq
  rw [ou_low_frequency_spectral, ou_cutoff_spectrum_apply] at hq
  apply hs q
  intro hz
  exact hq (by rw [show ouRealSchwartzFourier f p = 0 from hz, smul_zero])

/-- Deleting the low-frequency residual from a compact-frequency test
produces an annular test. -/
public theorem ou_remove_low_frequency_annular (f : SchwartzTestFn) {B r : ℝ} (hr : 0 < r)
    (hs : ∀ q, ouAngularFourier f q ≠ 0 → euclidNorm q ≤ B) :
    ∀ q, ouAngularFourier (f - ouLowFrequencyResidual r f) q ≠ 0 →
      euclidNorm q ∈ Icc (2 * Real.pi * r) B := by
  intro q hq
  let p : Space := (2 * Real.pi)⁻¹ • WithLp.toLp 2 q
  change ouRealSchwartzFourier (f - ouLowFrequencyResidual r f) p ≠ 0 at hq
  rw [map_sub, sub_apply, ou_low_frequency_spectral, ou_cutoff_spectrum_apply] at hq
  have hbase : ouRealSchwartzFourier f p ≠ 0 := by
    intro hz
    rw [hz, smul_zero, sub_zero] at hq
    exact hq rfl
  have hP : (2 * Real.pi) * ‖p‖ = euclidNorm q := by
    rw [show p = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
      ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, EuclideanSpace.norm_eq]
    simp [euclidNorm, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, hs q hbase⟩
  rw [← hP]
  apply mul_le_mul_of_nonneg_left _ Real.two_pi_pos.le
  by_contra! h
  have hOne : ouFrequencyBump (r⁻¹ • p) = 1 := ouFrequencyBump.one_of_mem_closedBall
    (by change dist (r⁻¹ • p) 0 ≤ 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]
        exact (div_le_one hr).mpr h.le)
  rw [hOne, one_smul, sub_self] at hq
  exact hq rfl

end Phi44.Proofs
