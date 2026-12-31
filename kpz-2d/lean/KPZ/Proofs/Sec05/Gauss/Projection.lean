module

public import KPZ.Proofs.Sec05.Gauss.FormTests

/-!
Projecting onto the Gaussian ground state leaves a test controlled by
Gaussian Poincaré. The gap here comes from the rotation proof.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Bounded (C^1) tests with bounded derivative, including a compact test
minus its Gaussian mean. -/
public structure GaussBoundedTest (p : E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 p
  bounded : ∃ K : ℝ, 0 ≤ K ∧ (∀ x, ‖p x‖ ≤ K) ∧ (∀ x, ‖fderiv ℝ p x‖ ≤ K)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_bounded_of_compact {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨C, hC⟩ := ((show IsCompact (tsupport f) from hc).image hf.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A compact (C^1) test and its derivative are bounded. -/
public theorem gauss_bounded_test_of_compact {p : E → ℝ} (hp : ContDiff ℝ 1 p)
    (hc : HasCompactSupport p) : GaussBoundedTest p := by
  obtain ⟨A, hA, hA'⟩ := gauss_bounded_of_compact hp.continuous hc
  obtain ⟨B, hB, hB'⟩ := gauss_bounded_of_compact (hp.continuous_fderiv one_ne_zero) (hc.fderiv ℝ)
  exact ⟨hp, max A B, hA.trans (le_max_left _ _), fun x => (hA' x).trans (le_max_left _ _),
    fun x => (hB' x).trans (le_max_right _ _)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Subtracting a constant preserves the bounded-test conditions. -/
public theorem GaussBoundedTest.sub_const {p : E → ℝ} (hp : GaussBoundedTest p) (b : ℝ) :
    GaussBoundedTest (fun x => p x - b) := by
  obtain ⟨K, hK, hK₀, hK₁⟩ := hp.bounded
  refine ⟨hp.smooth.sub contDiff_const, K + ‖b‖, by positivity, ?_, ?_⟩
  · exact fun x => (norm_sub_le _ _).trans (add_le_add_left (hK₀ x) _)
  · intro x
    rw [((hp.smooth.differentiable one_ne_zero x).hasFDerivAt.sub_const b).fderiv]
    exact (hK₁ x).trans (le_add_of_nonneg_right (norm_nonneg _))

/-- The ground-state transform of a bounded (C^1) test has finite energy. -/
public theorem GaussBoundedTest.form_test {p : E → ℝ} (hp : GaussBoundedTest p) :
    GaussFormTest (fun x => gaussWave E x * p x) := by
  obtain ⟨K, hK, h₀, h₁⟩ := hp.bounded
  exact gauss_wave_form_test hp.smooth hK h₀ h₁

/-- Bounded tests have first and second Gaussian moments. -/
public theorem GaussBoundedTest.memLp_two {p : E → ℝ} (hp : GaussBoundedTest p) :
    MemLp p 2 (stdGaussian E) := by
  obtain ⟨K, hK, h₀, _⟩ := hp.bounded
  apply (memLp_two_iff_integrable_sq hp.smooth.continuous.aestronglyMeasurable).2
  exact gauss_integrable_of_growth (hp.smooth.continuous.pow 2).aestronglyMeasurable 0 (sq_nonneg K)
    (fun x => by
      rw [norm_pow, pow_zero, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (h₀ x) 2)

/-- The free oscillator energy controls the ordinary squared norm in
dimension at least two. -/
public theorem gauss_free_mass {p : E → ℝ} (hp : GaussBoundedTest p)
    (hd : 1 ≤ (Module.finrank ℝ E : ℝ) / 2) :
    let g (x : E) := gaussWave E x * p x
    (∫ x, g x ^ 2) ≤ gaussOscillatorEnergy (fun _ => 1) g := by
  obtain ⟨K, hK, h₀, h₁⟩ := hp.bounded
  obtain ⟨_, _, _, _, hE⟩ := gauss_free_oscillator hp.smooth hK h₀ h₁
  dsimp only
  rw [hE]
  exact (le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) hd).trans
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))

/-- The free oscillator has a strictly positive gap on the mean-zero
Gaussian component of a test. -/
public theorem gauss_free_gap {p : E → ℝ} (hp : GaussBoundedTest p)
    (hmean : (∫ x, p x ∂stdGaussian E) = 0) :
    let g (x : E) := gaussWave E x * p x
    ((Module.finrank ℝ E : ℝ) / 2 + 8 / Real.pi ^ 2) * (∫ x, g x ^ 2) ≤
      gaussOscillatorEnergy (fun _ => 1) g := by
  obtain ⟨K, hK, h₀, h₁⟩ := hp.bounded
  obtain ⟨_, _, _, hnorm, hE⟩ := gauss_free_oscillator hp.smooth hK h₀ h₁
  have H := gauss_spectral_gap hp.smooth hK h₀ h₁
  rw [variance_eq_sub hp.memLp_two, hmean, zero_pow (by decide : 2 ≠ 0), sub_zero] at H
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ 8 / Real.pi ^ 2 by positivity)
  have he : (8 / Real.pi ^ 2) * (Real.pi ^ 2 / 8) = 1 := by field_simp [hpi.ne']
  rw [← mul_assoc, he, one_mul] at H'
  dsimp only
  rw [hE, add_mul, hnorm]
  exact add_le_add_right H' _

/-- Coercivity follows from the free gap and the two small form perturbations. -/
public theorem gauss_oscillator_coercive {M A p : E → ℝ} {H e : ℝ}
    (hM : Continuous M) (hMb : ∀ x, ‖M x‖ ≤ H) (hM₀ : ∀ x, 1 ≤ M x)
    (hA : Continuous A) (hAb : ∀ x, ‖A x‖ ≤ H)
    (hp : GaussBoundedTest p) (hmean : (∫ x, p x ∂stdGaussian E) = 0)
    (hpert : let d := (Module.finrank ℝ E : ℝ) / 2
     let δ := 8 / Real.pi ^ 2
     let g (x : E) := gaussWave E x * p x
     let D := gaussOscillatorEnergy M g
     0 ≤ e ∧ (d + 1) * e ≤ δ / (2 * (d + δ)) ∧
       (∫ x, M x ^ 2 * g x ^ 2) - (∫ x, g x ^ 2) ≤ e * D ∧
       (∫ x, M x ^ 2 * |A x| * g x ^ 2) ≤ e * D) :
    let d := (Module.finrank ℝ E : ℝ) / 2
    let δ := 8 / Real.pi ^ 2
    let g (x : E) := gaussWave E x * p x
    (δ / (2 * (d + δ))) * gaussOscillatorEnergy M g ≤ gaussOscillatorForm M A g g := by
  dsimp only at hpert ⊢
  let d := (Module.finrank ℝ E : ℝ) / 2
  let δ := 8 / Real.pi ^ 2
  let g (x : E) := gaussWave E x * p x
  let D := gaussOscillatorEnergy M g
  let J := ∫ x, g x ^ 2
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hpos : 0 < d + δ := by positivity
  obtain ⟨he, he', hmass, hres⟩ := hpert
  change (d + 1) * e ≤ δ / (2 * (d + δ)) at he'
  have hg := hp.form_test
  have hD₀ : 0 ≤ D := integral_nonneg fun _ => by positivity
  have hgap := (gauss_free_gap hp hmean).trans (gauss_oscillator_energy_mono hM hMb hM₀ hg)
  change (d + δ) * J ≤ D at hgap
  have hJ : J ≤ D / (d + δ) := (le_div_iff₀ hpos).2 (by rwa [mul_comm])
  have hJ' := mul_le_mul_of_nonneg_left hJ hd
  have hEq : d * (D / (d + δ)) = (1 - δ / (d + δ)) * D := by
    field_simp [hpos.ne']
    ring
  rw [hEq] at hJ'
  have hbound : (∫ x, M x ^ 2 * A x * g x ^ 2) ≤ ∫ x, M x ^ 2 * |A x| * g x ^ 2 := by
    have H₀ := (gauss_weighted_energy_integrable hM hMb hg).1
    have H₁ := (gauss_bounded_mul_integrable hA hAb H₀).congr
      (ae_of_all _ fun x => by ring : (fun x => A x * (M x ^ 2 * g x ^ 2)) =ᵐ[volume]
        fun x => M x ^ 2 * A x * g x ^ 2)
    have H₂ := (gauss_bounded_mul_integrable hA.abs (fun x => by simpa using hAb x) H₀).congr
      (ae_of_all _ fun x => by ring : (fun x => |A x| * (M x ^ 2 * g x ^ 2)) =ᵐ[volume]
        fun x => M x ^ 2 * |A x| * g x ^ 2)
    exact integral_mono H₁ H₂ fun x => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hmass hd
  have hh := mul_le_mul_of_nonneg_right he' hD₀
  change (δ / (2 * (d + δ))) * D ≤ gaussOscillatorForm M A g g
  rw [gauss_oscillator_diagonal hM hMb hA hAb hg]
  have hquot : δ / (d + δ) = 2 * (δ / (2 * (d + δ))) := by field_simp [hpos.ne']
  rw [hquot] at hJ'
  change _ ≤ D - d * (∫ x, M x ^ 2 * g x ^ 2) - ∫ x, M x ^ 2 * A x * g x ^ 2
  change d * ((∫ x, M x ^ 2 * g x ^ 2) - J) ≤ d * (e * D) at hm
  change (∫ x, M x ^ 2 * |A x| * g x ^ 2) ≤ e * D at hres
  linarith only [hJ', hm, hh, hbound, hres]

end KPZ
