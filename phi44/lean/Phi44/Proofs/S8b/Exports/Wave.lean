module

public import Phi44.Defs.S8b.Waves
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Complex.Trigonometric
import Phi44.Proofs.S7.Ref.Form

/-!
# Calculus and integrability of the normalized waves

The normalization and the derivatives of the waves are those of
`paper/phi44.tex`, line 2476. The moment input is at lines 2491–2493.
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Every wave is a smooth linear function of the field. -/
public theorem exports_wave_contDiff (j : TorusSite N) : ContDiff ℝ ∞ (wave j) := by
  unfold wave
  exact ContDiff.sum fun x _ =>
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ x))

/-- The derivative of the wave in a site direction is its Fourier coefficient. -/
public theorem exports_partialAt_wave (j x : TorusSite N) (φ : TorusField N) :
    partialAt (wave j) x φ = waveCoeff j x := by
  classical
  have h (y : TorusSite N) (_ : y ∈ (Finset.univ : Finset (TorusSite N))) :
      HasFDerivAt (fun ψ : TorusField N => waveCoeff j y * (ψ y : ℂ))
        (waveCoeff j y • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj y))) φ :=
    (Complex.ofRealCLM.hasFDerivAt.comp φ (ContinuousLinearMap.proj y).hasFDerivAt).const_mul _
  unfold partialAt wave
  rw [show (fun ψ : TorusField N => ∑ y, waveCoeff j y * (ψ y : ℂ)) =
      ∑ y, (fun ψ : TorusField N => waveCoeff j y * (ψ y : ℂ)) by
    funext ψ
    rw [Finset.sum_apply], (HasFDerivAt.sum h).fderiv]
  simp [Pi.single_apply, smul_eq_mul, apply_ite Complex.ofReal]

/-- A wave lies in (L^2) whenever the sites have the second moment in (S3). -/
public theorem exports_memLp_wave {μ : Measure (TorusField N)}
    (hμ : ∀ x : TorusSite N, (∫⁻ φ, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ) ≠ (⊤ : ℝ≥0∞))
    (j : TorusSite N) : MemLp (wave j) 2 μ := by
  have hc (x : TorusSite N) : MemLp (fun φ : TorusField N => (φ x : ℂ)) 2 μ := by
    have hm : AEStronglyMeasurable (fun φ : TorusField N => (φ x : ℂ)) μ :=
      (Complex.continuous_ofReal.comp (continuous_apply x)).aestronglyMeasurable
    rw [memLp_iff]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm]
    norm_num
    apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
    simpa only [← ofReal_norm, Complex.norm_real, ENNReal.rpow_two] using hμ x
  unfold wave
  exact memLp_finsetSum _ (fun x _ => (hc x).const_mul _)

/-- The squared gradient norm of the wave is one, as in line 2476. -/
public theorem exports_sqNormField_wave {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    (j : TorusSite N) : sqNormField μ (classicalGrad (wave j)) = 1 := by
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have htop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hc (x : TorusSite N) : ‖waveCoeff j x‖ₑ ^ 2 = ((N : ℝ≥0∞) ^ 4)⁻¹ := by
    unfold waveCoeff
    rw [enorm_mul, Complex.enorm_exp_ofReal_mul_I, mul_one, enorm_inv, enorm_pow,
      ← ENNReal.inv_pow, ← pow_mul]
    simp [enorm_eq_nnnorm]
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  suffices (∑ x : TorusSite N, ‖waveCoeff j x‖ₑ ^ 2) = 1 by
    simp only [sqNormField, classicalGrad, exports_partialAt_wave, this, lintegral_const,
      measure_univ, mul_one]
  simp only [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ hN) (ENNReal.pow_ne_top htop)

/-- The variance of a wave is positive under a normalized Gibbs density. -/
public theorem exports_sqNorm_wave_pos {H : TorusField N → ℝ} (hH : HasGibbsDensity H)
    (j : TorusSite N) : 0 < sqNorm (gibbsLaw H) (wave j) := by
  have hvol : (volume : Measure (TorusField N)) ≪ gibbsLaw H := absolutelyContinuous_tilted hH.1
  let : (gibbsLaw H).IsOpenPosMeasure := hvol.isOpenPosMeasure
  by_contra! h
  have hzero : (∫⁻ φ, ‖wave j φ‖ₑ ^ 2 ∂gibbsLaw H) = 0 := le_antisymm h bot_le
  have hw := (exports_wave_contDiff j).continuous
  have hae : wave j =ᵐ[gibbsLaw H] 0 := by
    have hm : Measurable (fun φ => ‖wave j φ‖ₑ ^ 2) := by
      have hmeas : Measurable (fun φ => ENNReal.ofReal (‖wave j φ‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hw.norm.pow 2).measurable
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hmeas
    filter_upwards [(lintegral_eq_zero_iff hm).mp hzero] with φ hφ
    exact enorm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hφ)
  have heq := Measure.eq_of_ae_eq hae hw continuous_const
  have hder := exports_partialAt_wave j 0 0
  rw [heq] at hder
  have hcoeff : waveCoeff j 0 ≠ 0 := by
    unfold waveCoeff
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast NeZero.ne N)))
      (Complex.exp_ne_zero _)
  have hzeroDeriv : partialAt (0 : TorusField N → ℂ) 0 0 = 0 := by
    unfold partialAt
    rw [show (0 : TorusField N → ℂ) = (fun _ => 0) by rfl, fderiv_const_apply, zero_apply]
  exact hcoeff (hder.symm.trans hzeroDeriv)

/-- The moment bound (S3) supplies the (L^2) guards for both kinds of wave. -/
public theorem exports_memLp_waves_of_moments {b Q M : ℕ} [NeZero b] [NeZero Q]
    {C mass g : ℝ} {n m : ℕ} (hm : m ≤ n) (h : SubGaussianMoments b Q M C mass g n) :
    (∀ j, MemLp (wave j) 2 (levelLaw b Q M mass g m)) ∧
    (∀ j, MemLp (wave j) 2 (spinLaw b Q M mass g)) := by
  obtain ⟨hl, hs⟩ := h 2 le_rfl
  have hfin {x : ℝ≥0∞} (hx : x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * Real.sqrt 2)) : x ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.top_rpow_of_pos (by norm_num)] at hx
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hx)
  exact ⟨exports_memLp_wave (fun x => hfin (hl m hm x)), exports_memLp_wave (fun x => hfin (hs x))⟩

/-- The Fourier character of the wave under translation, with the sign of line 2509. -/
public theorem exports_wave_translate (j y : TorusSite N) (φ : TorusField N) :
    wave j (fun x => φ (x + y)) = Complex.exp (-(wavePhase j y * Complex.I)) * wave j φ := by
  have he (x : TorusSite N) : formWave j (x + y) = formWave j x * formWave j y := by
    simp only [formWave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
  have hc (x : TorusSite N) :
      waveCoeff j x = Complex.exp (-(wavePhase j y * Complex.I)) * waveCoeff j (x + y) := by
    unfold waveCoeff
    change _ = _ * (((N : ℂ) ^ 2)⁻¹ * formWave j (x + y))
    rw [he]
    change _ = _ * (((N : ℂ) ^ 2)⁻¹ *
      (Complex.exp (wavePhase j x * Complex.I) * Complex.exp (wavePhase j y * Complex.I)))
    have hy : Complex.exp (-(wavePhase j y * Complex.I)) *
        Complex.exp (wavePhase j y * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination - ((N : ℂ) ^ 2)⁻¹ * Complex.exp (wavePhase j x * Complex.I) * hy
  conv_lhs =>
    unfold wave
    enter [2, x]
    rw [hc x, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  unfold wave
  exact Equiv.sum_comp (Equiv.addRight y) (fun x => waveCoeff j x * (φ x : ℂ))

end Phi44.Proofs
