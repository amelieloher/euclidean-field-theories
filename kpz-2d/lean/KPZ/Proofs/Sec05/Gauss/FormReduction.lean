module

public import KPZ.Proofs.Sec05.Gauss.Projection

/-!
Ground-state projection and absorption of the mixed oscillator term.
-/

open Filter MeasureTheory ProbabilityTheory Laplacian
open scoped ENNReal ContDiff

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem gauss_projected_estimate {b u B κ D Q₀ Q₁ Q₂ L : ℝ}
    (_hu : 0 ≤ u) (_hB : 0 ≤ B) (hκ : 0 < κ) (hD : 0 ≤ D)
    (h₀ : -Q₀ ≤ L) (h₁ : |Q₁| ≤ B * u * Real.sqrt D) (h₂ : κ * D ≤ Q₂) :
    -(b ^ 2 * Q₀ + 2 * b * Q₁ + Q₂) ≤ b ^ 2 * (L + (B ^ 2 / κ) * u ^ 2) := by
  have hb (x : ℝ) : -x * b ≤ |b| * |x| := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_neg, mul_comm]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg b)
  have h₄ := mul_le_mul_of_nonneg_left h₀ (sq_nonneg b)
  have hsq := sq_nonneg (κ * Real.sqrt D - |b| * B * u)
  have hsqrt := Real.sq_sqrt hD
  have hY : 2 * (|b| * (B * u * Real.sqrt D)) - κ * D ≤
      b ^ 2 * ((B ^ 2 / κ) * u ^ 2) := by
    apply le_of_mul_le_mul_left ?_ hκ
    rw [show κ * (b ^ 2 * (B ^ 2 / κ * u ^ 2)) = b ^ 2 * B ^ 2 * u ^ 2 by
      field_simp [hκ.ne']]
    have hsq' : 0 ≤ (κ * Real.sqrt D) ^ 2 - 2 * (κ * Real.sqrt D) * (|b| * B * u) +
        (|b| * B * u) ^ 2 := by linarith only [hsq]
    rw [mul_pow, hsqrt, mul_pow, mul_pow, sq_abs] at hsq'
    linarith only [hsq']
  have hb' := hb Q₁
  linarith only [hY, hb', h₃, h₄, h₂]

/-- A reference-form bound plus the orthogonal estimates gives the desired
bound on each compact test after conjugation. -/
public theorem gauss_form_from_projection {M A V f : E → ℝ} {H u B κ L : ℝ}
    (hM : ContDiff ℝ 2 M) (hM₀ : ∀ x, 1 ≤ M x) (hMb : ∀ x, ‖M x‖ ≤ H)
    (hA : Continuous A) (hAb : ∀ x, ‖A x‖ ≤ H) (hV : Continuous V)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hAeq : ∀ x, Δ M x + 2 * V x * M x = A x * M x)
    (hu : 0 ≤ u) (hB : 0 ≤ B) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hRef : -gaussOscillatorForm M A (gaussWave E) (gaussWave E) ≤ L)
    (hcoer : ∀ p : E → ℝ, GaussBoundedTest p → (∫ x, p x ∂stdGaussian E) = 0 →
      let g (x : E) := gaussWave E x * p x
      κ * gaussOscillatorEnergy M g ≤ gaussOscillatorForm M A g g)
    (hmixed : ∀ p : E → ℝ, GaussBoundedTest p → (∫ x, p x ∂stdGaussian E) = 0 →
      let g (x : E) := gaussWave E x * p x
      |gaussOscillatorForm M A (gaussWave E) g| ≤ B * u * Real.sqrt (gaussOscillatorEnergy M g)) :
    -(∫ x, (‖gradient f x‖ ^ 2 - 2 * V x * f x ^ 2) ∂stdGaussian E) ≤
      (L + (B ^ 2 / κ) * u ^ 2) * ∫ x, f x ^ 2 ∂stdGaussian E := by
  let μ := stdGaussian E
  let φ := gaussWave E
  let p (x : E) := f x / M x
  let g (x : E) := φ x * p x
  have hMp (x : E) : 0 < M x := zero_lt_one.trans_le (hM₀ x)
  have hp : ContDiff ℝ 1 p := hf.div (hM.of_le (by norm_num)) (fun x => (hMp x).ne')
  have hpc : HasCompactSupport p := by
    refine HasCompactSupport.of_support_subset_isCompact hfc ?_
    intro x hx
    by_contra hn
    exact hx (show f x / M x = 0 by rw [image_eq_zero_of_notMem_tsupport hn, zero_div])
  have hg : ContDiff ℝ 1 g := ((contDiff_infty.mp gauss_wave_smooth) 1).mul hp
  have hgc : HasCompactSupport g := hpc.mul_left (f := φ)
  have he (x : E) : φ x * f x = M x * g x := by dsimp only [g, p]; field_simp [(hMp x).ne']
  have hz := gauss_form_conjugation hM hV hf hfc hg hgc he hAeq
  change -(∫ x, (‖gradient f x‖ ^ 2 - 2 * V x * f x ^ 2) ∂μ) ≤ _
  rw [hz]
  let b := ∫ x, p x ∂μ
  let p₁ (x : E) := p x - b
  let g₁ (x : E) := φ x * p₁ x
  have hpb := gauss_bounded_test_of_compact hp hpc
  have hp₁ : GaussBoundedTest p₁ := hpb.sub_const b
  have hMean : (∫ x, p₁ x ∂μ) = 0 := by
    change (∫ x, p x - b ∂μ) = 0
    rw [integral_sub (hpb.memLp_two.integrable (by norm_num)) (integrable_const b),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact sub_self _
  have hDecomp : g = fun x => b * φ x + g₁ x := by
    funext x
    dsimp only [g, g₁, p₁]
    ring
  have hq := gauss_oscillator_expand hM.continuous hMb hA hAb gauss_ground_form_test hp₁.form_test b
  change -gaussOscillatorForm M A g g ≤ _
  rw [hDecomp, hq]
  have hm := gauss_projected_estimate (b := b) hu hB hκ
    (D := gaussOscillatorEnergy M g₁) (by exact integral_nonneg fun _ => by positivity)
    hRef (hmixed p₁ hp₁ hMean) (hcoer p₁ hp₁ hMean)
  refine hm.trans ?_
  have hvar := variance_nonneg p μ
  rw [variance_eq_sub hpb.memLp_two] at hvar
  have hvar' : b ^ 2 ≤ ∫ x, p x ^ 2 ∂μ := by
    change 0 ≤ (∫ x, p x ^ 2 ∂μ) - b ^ 2 at hvar
    linarith only [hvar]
  have hfb := (gauss_bounded_test_of_compact hf hfc).memLp_two.integrable_sq
  have hpp (x : E) : p x ^ 2 ≤ f x ^ 2 := by
    dsimp only [p]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (hMp x))]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (hM₀ x))
  have hbb := hvar'.trans (integral_mono hpb.memLp_two.integrable_sq hfb hpp)
  rw [mul_comm (b ^ 2)]
  exact mul_le_mul_of_nonneg_left hbb
    (show 0 ≤ L + (B ^ 2 / κ) * u ^ 2 by positivity)

end KPZ
