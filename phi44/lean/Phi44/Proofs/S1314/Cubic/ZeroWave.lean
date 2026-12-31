module

public import Phi44.Proofs.S1314.Cubic.WickDomain
public import Phi44.Proofs.S1314.Cubic.EnergyNorms

/-!
# The wave at zero momentum

The gradient of the spatial average has constant entries. Its
energy is one, and its weak generator is the classical score
tested against that gradient.
-/

open Matrix MeasureTheory Finset Complex
open scoped Matrix ENNReal ContDiff ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

@[expose] public noncomputable def cubicZeroWaveGradient (N : ℕ) :
    TorusField N → TorusSite N → ℂ := fun _ _ => ((N : ℂ) ^ 2)⁻¹

private noncomputable def cubeAverage (N : ℕ) [NeZero N] : TorusField N →L[ℝ] ℝ :=
  ((N : ℝ) ^ 2)⁻¹ • ∑ i, ContinuousLinearMap.proj i

private theorem cubic_zero_wave_real (φ : TorusField N) :
    wave (0 : TorusSite N) φ = (cubeAverage N φ : ℂ) := by
  simp [wave, waveCoeff, wavePhase, cubeAverage, Finset.mul_sum]

private theorem cube_average_dir (i : TorusSite N) :
    cubeAverage N (Pi.single i (1 : ℝ)) = ((N : ℝ) ^ 2)⁻¹ := by
  simp only [cubeAverage, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply, Finset.sum_ite_eq', mem_univ, ite_true, mul_one]

/-- At zero momentum the wave is in the domain of the weak generator
under the finite Gibbs law with the moment and score bounds of Step 3. -/
public theorem cubic_zero_wave_weakGenerator {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    [IsFiniteMeasure (gibbsLaw H)]
    (hmom : ∀ i : TorusSite N, ∀ n : ℕ, MemLp (fun φ => φ i) n (gibbsLaw H))
    {L : ℝ} (hL : ∀ φ, ‖iteratedFDeriv ℝ 2 H φ‖ ≤ L) :
    IsWeakGenerator (gibbsLaw H) (wave (0 : TorusSite N)) (cubicZeroWaveGradient N)
      (generator H (wave (0 : TorusSite N))) := by
  let a := ((N : ℝ) ^ 2)⁻¹
  let f := cubeAverage N
  obtain ⟨B, hB, hs⟩ := cubic_score_linear_growth H hH hL
  have hf (i : TorusSite N) : sitePartial i f = fun _ => a := by
    funext φ
    unfold sitePartial
    rw [f.fderiv]
    exact cube_average_dir i
  have hWave : wave (0 : TorusSite N) = fun φ => (f φ : ℂ) := funext cubic_zero_wave_real
  have hWavePartial (i : TorusSite N) : partialAt (wave (0 : TorusSite N)) i = fun _ => (a : ℂ) := by
    rw [hWave]
    funext φ
    change fderiv ℝ (Complex.ofRealCLM.comp f) φ (Pi.single i 1) = _
    rw [(Complex.ofRealCLM.comp f).fderiv]
    change (f (Pi.single i 1) : ℂ) = _
    rw [cube_average_dir]
  have hWin : MemLp (fun φ => (f φ : ℂ)) 2 (gibbsLaw H) := by
    have he (φ : TorusField N) : (f φ : ℂ) = ∑ i, (a : ℂ) * (φ i : ℂ) := by
      simp only [f, cubeAverage, _root_.smul_apply, ContinuousLinearMap.proj_apply, _root_.sum_apply,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, a]
    simp_rw [he]
    exact memLp_finsetSum _ fun i _ => (hmom i 2).ofReal.const_mul _
  have hWg (i : TorusSite N) : MemLp (fun φ => (sitePartial i f φ : ℂ)) 2 (gibbsLaw H) := by
    rw [hf]
    exact memLp_const _
  have hWl (i : TorusSite N) : MemLp (fun φ => ((sitePartial i (sitePartial i f) φ -
      sitePartial i H φ * sitePartial i f φ : ℝ) : ℂ)) 2 (gibbsLaw H) := by
    have hh := cubic_memLp_of_field_growth hmom _ (Complex.continuous_ofReal.comp
      ((hH.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := Pi.single i 1))).continuous)
      1 hB (fun φ => by
        change ‖(sitePartial i H φ : ℂ)‖ ≤ B * (1 + ‖φ‖) ^ 1
        simpa only [Complex.norm_real, Real.norm_eq_abs, pow_one] using hs i φ)
    have hh' : MemLp (fun φ => (sitePartial i H φ : ℂ)) 2 (gibbsLaw H) := hh
    rw [hf]
    have hzero (φ : TorusField N) : sitePartial i (fun _ => a) φ = 0 := by
      simp [sitePartial]
    simp only [hzero, zero_sub, Complex.ofReal_neg, Complex.ofReal_mul]
    exact (hh'.mul_const (a : ℂ)).neg
  have he := cubic_smooth_weakGenerator hH f f.contDiff hWin hWg hWl
  have hgen : generator H (wave (0 : TorusSite N)) = fun φ =>
      ((∑ i, (sitePartial i (sitePartial i f) φ - sitePartial i H φ * sitePartial i f φ) : ℝ) : ℂ) := by
    funext φ
    simp only [generator, hWavePartial, hf, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul]
    simp [partialAt, sitePartial]
  rw [hgen, hWave]
  convert he using 1
  funext φ i
  simp only [hf, cubicZeroWaveGradient, a, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- The constant gradient has unit norm under a probability law. -/
public theorem cubic_zero_wave_gradient_energy {μ : Measure (TorusField N)} [IsProbabilityMeasure μ] :
    l2InnerField μ (cubicZeroWaveGradient N) (cubicZeroWaveGradient N) = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hCard : Fintype.card (TorusSite N) = N ^ 4 := by simp [TorusSite]
  simp only [l2InnerField, cubicZeroWaveGradient, map_inv₀, map_pow, conj_natCast,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hCard, Nat.cast_pow, integral_const, probReal_univ, one_smul]
  field_simp [hN]

/-- Uniform entrywise mean control bounds the pairing with the
constant normalized wave gradient. -/
public theorem cubic_zero_wave_gradient_pairing {μ : Measure (TorusField N)} [IsFiniteMeasure μ]
    {F : TorusField N → ℝ} {M : ℝ}
    (hF : ∀ i : TorusSite N, MemLp (fun φ => (sitePartial i F φ : ℂ)) 2 μ)
    (hM : ∀ i : TorusSite N, |∫ φ, sitePartial i F φ ∂μ| ≤ M / (N : ℝ) ^ 2) :
    ‖l2InnerField μ (fun φ i => (sitePartial i F φ : ℂ)) (cubicZeroWaveGradient N)‖ ≤ M := by
  let a := ((N : ℝ) ^ 2)⁻¹
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h (i : TorusSite N) : Integrable (fun φ => sitePartial i F φ * a) μ :=
    ((hF i).re.integrable (by norm_num)).mul_const a
  change ‖∫ φ, ∑ i, conj (sitePartial i F φ : ℂ) * ((N : ℂ) ^ 2)⁻¹ ∂μ‖ ≤ M
  simp only [conj_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  change |∫ φ, ∑ i, sitePartial i F φ * a ∂μ| ≤ M
  rw [integral_finsetSum _ (fun i _ => h i)]
  have ha : 0 ≤ a := inv_nonneg.mpr (sq_nonneg _)
  simp only [integral_mul_const, ← sum_mul, abs_mul, abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hM i))
    ha).trans_eq ?_
  have hCard : Fintype.card (TorusSite N) = N ^ 4 := by simp [TorusSite]
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ, hCard, Nat.cast_pow, a]
  field_simp [hN]

end Phi44.Proofs
