module

public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.S12.Exist.Sobolev
import Phi44.Proofs.S7.Ref.Form
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The normalized wave of paper line 2476 and its weak gradient. -/

public section

open MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate

namespace Phi44.Proofs.S12Exist

variable {N : ℕ} [NeZero N]

/-- Every wave is a smooth linear function of the field. -/
public theorem waveSmooth (j : TorusSite N) : ContDiff ℝ ∞ (wave j) := by
  unfold wave
  exact ContDiff.sum fun x _ =>
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ x))

/-- The derivative of the wave in a site direction is its Fourier coefficient. -/
public theorem wavePartial (j x : TorusSite N) (φ : TorusField N) :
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

/-- The squared gradient norm of the wave is one, as in line 2476. -/
public theorem waveGrad_sqNorm {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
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
    simp only [sqNormField, classicalGrad, wavePartial, this, lintegral_const,
      measure_univ, mul_one]
  simp only [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ hN) (ENNReal.pow_ne_top htop)

/-- The variance of a wave is positive under a normalized Gibbs density. -/
public theorem wave_sqNorm_pos {H : TorusField N → ℝ} (hH : HasGibbsDensity H)
    (j : TorusSite N) : 0 < sqNorm (gibbsLaw H) (wave j) := by
  have hvol : (volume : Measure (TorusField N)) ≪ gibbsLaw H := absolutelyContinuous_tilted hH.1
  let : (gibbsLaw H).IsOpenPosMeasure := hvol.isOpenPosMeasure
  by_contra! h
  have hzero : (∫⁻ φ, ‖wave j φ‖ₑ ^ 2 ∂gibbsLaw H) = 0 := le_antisymm h bot_le
  have hw := (waveSmooth j).continuous
  have hae : wave j =ᵐ[gibbsLaw H] 0 := by
    have hm : Measurable (fun φ => ‖wave j φ‖ₑ ^ 2) := by
      have hmeas : Measurable (fun φ => ENNReal.ofReal (‖wave j φ‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hw.norm.pow 2).measurable
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hmeas
    filter_upwards [(lintegral_eq_zero_iff hm).mp hzero] with φ hφ
    exact enorm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hφ)
  have heq := Measure.eq_of_ae_eq hae hw continuous_const
  have hder := wavePartial j 0 0
  rw [heq] at hder
  have hcoeff : waveCoeff j 0 ≠ 0 := by
    unfold waveCoeff
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast NeZero.ne N)))
      (Complex.exp_ne_zero _)
  have hzeroDeriv : partialAt (0 : TorusField N → ℂ) 0 0 = 0 := by
    unfold partialAt
    rw [show (0 : TorusField N → ℂ) = (fun _ => 0) by rfl, fderiv_const_apply, zero_apply]
  exact hcoeff (hder.symm.trans hzeroDeriv)

/-- The Fourier character of the wave under translation, with the sign of line 2509. -/
public theorem wave_translate (j y : TorusSite N) (φ : TorusField N) :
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


theorem waveCoeff_ne_zero (j i : TorusSite N) : waveCoeff j i ≠ 0 := by
  unfold waveCoeff
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast NeZero.ne N)))
    (Complex.exp_ne_zero _)

theorem waveCoeff_add (j a i : TorusSite N) :
    waveCoeff j (a + i) = Complex.exp (wavePhase j a * Complex.I) * waveCoeff j i := by
  have he : formWave j (a + i) = formWave j a * formWave j i := by
    simp only [formWave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
  change ((N : ℂ) ^ 2)⁻¹ * formWave j (a + i) =
    formWave j a * (((N : ℂ) ^ 2)⁻¹ * formWave j i)
  rw [he, mul_left_comm]

theorem wave_memLp {μ : Measure (TorusField N)}
    (hi : ∀ i : TorusSite N, MemLp (fun φ : TorusField N => φ i) 2 μ) (k : TorusSite N) :
    MemLp (wave k) 2 μ := by
  unfold wave
  exact memLp_finsetSum _ (fun i _ => (Complex.ofRealCLM.comp_memLp' (hi i)).const_mul _)

theorem waveWeakGrad {μ : Measure (TorusField N)} [IsFiniteMeasure μ]
    {k : TorusSite N} (hk : MemLp (wave k) 2 μ) :
    IsWeakGrad μ (wave k) (fun _ => waveCoeff k) := by
  refine ⟨hk, fun i => memLp_const _, fun ψ hs hc i => ?_⟩
  have hψ' : Continuous (partialAt ψ i) :=
    ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hc' : HasCompactSupport (partialAt ψ i) := hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
  have h₁ : Integrable (fun φ => wave k φ * ((partialAt ψ i φ : ℝ) : ℂ)) volume :=
    ((waveSmooth k).continuous.mul (Complex.continuous_ofReal.comp hψ')).integrable_of_hasCompactSupport
      (hc'.comp_left Complex.ofReal_zero).mul_left
  have h₂ : Integrable (fun φ => waveCoeff k i * (ψ φ : ℂ)) volume :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hs.continuous)).integrable_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero).mul_left
  have h₃ : Integrable (fun φ => wave k φ * (ψ φ : ℂ)) volume :=
    ((waveSmooth k).continuous.mul (Complex.continuous_ofReal.comp hs.continuous)).integrable_of_hasCompactSupport
      (hc.comp_left Complex.ofReal_zero).mul_left
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip)
    (μ := volume) (v := Pi.single i 1) (f := wave k) (g := ψ)
  have he (r : ℝ) (z : ℂ) : r • z = z * (r : ℂ) := by rw [Complex.real_smul, mul_comm]
  have hpd (φ : TorusField N) : fderiv ℝ (wave k) φ (Pi.single i 1) = waveCoeff k i :=
    wavePartial k i φ
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, he, hpd] at h
  exact ⟨h₁, h₂, h h₂ h₁ h₃ (fun φ _ => (waveSmooth k).differentiable (by simp) φ)
    (fun φ _ => hs.differentiable (by simp) φ)⟩

theorem waveGrad_sum (j : TorusSite N) :
    (∑ i, conj (waveCoeff j i) * waveCoeff j i) = 1 := by
  let μ : Measure (TorusField N) := Measure.dirac 0
  have he (z : ℂ) : conj z * z = (‖z‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [he, ← Complex.ofReal_sum]
  have hs := waveGrad_sqNorm (μ := μ) j
  simp only [sqNormField, classicalGrad, wavePartial, lintegral_const, measure_univ, mul_one] at hs
  have hr : ENNReal.ofReal (∑ i : TorusSite N, ‖waveCoeff j i‖ ^ 2) = 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact hs
  have hh := congrArg ENNReal.toReal hr
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _), ENNReal.toReal_one] at hh
  rw [hh, Complex.ofReal_one]

end Phi44.Proofs.S12Exist
