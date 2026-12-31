module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Defs
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Differential

/-! # The zero-time harmonic correlation (L458–L463, L7818, L7834)

Identify the correlation with the finite component integrals. The normalization
gives the coincident-point value and an upper bound at all separations.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointAxial

/-- The harmonic tensor restricted to the spin sphere is continuous and has norm one. -/
theorem harmonic_sphere {n l : ℕ} (hn : 2 ≤ n) :
    Continuous (fun q : Sph n => harmonic l (q : Amb n)) ∧
      ∀ q : Sph n, ‖harmonic l (q : Amb n)‖ = 1 := by
  obtain ⟨P, c, hp⟩ := Bg.Harmonics.proof n l hn
  have h := (Bg.HarmonicDefs.proof n l P c hp).2
  have heq : (fun q : Sph n => harmonic l (q : Amb n)) =
      (fun q : Sph n => Bg.spinHarmonic P c q) := funext fun q => (h q).symm
  rw [heq]
  refine ⟨?_, fun q => ?_⟩
  · exact (Bg.Harmonics.harmonic_smooth P c).continuous.comp continuous_subtype_val
  · rw [← h q]
    exact hp.2.2 q

/-- Each scalar component of the zero-time correlation is the expectation of a product. -/
theorem harmonic_inner_zero {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (x y : ι)
    (i : Fin l → Fin n) :
    (inner ℂ (harmonicL2 μ l x i) (heat μ 0 (harmonicL2 μ l y i))).re =
      ∫ q, harmonic l (q x : Amb n) i * harmonic l (q y : Amb n) i ∂μ := by
  have hh : heat μ 0 = 1 := by simp [heat, graphHeat]
  rw [hh, one_apply_eq_self, L2.inner_def]
  have hx := (memLp_harmonic μ l x i).coeFn_toLp
  have hy := (memLp_harmonic μ l y i).coeFn_toLp
  have he : (∫ q, inner ℂ (harmonicL2 μ l x i q) (harmonicL2 μ l y i q) ∂μ) =
      ∫ q : Config ι n, ((harmonic l (q x : Amb n) i * harmonic l (q y : Amb n) i : ℝ) : ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hx, hy] with q hqx hqy
    change harmonicL2 μ l x i q = _ at hqx
    change harmonicL2 μ l y i q = _ at hqy
    rw [hqx, hqy]
    simp [Complex.ofReal_mul, mul_comm]
  rw [he, integral_complex_ofReal, Complex.ofReal_re]

/-- The static correlation equals the expectation of the tensor inner product. -/
theorem corrHarmonic_zero_integral {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (x y : ι) :
    corrHarmonic μ l 0 x y =
      ∫ q, inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q y : Amb n)) ∂μ := by
  unfold corrHarmonic
  simp only [harmonic_inner_zero]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with q
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  · intro i _
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
    · have hm (z : ι) : Measurable (fun q : Config ι n => harmonic l (q z : Amb n) i) :=
        (PiLp.continuous_apply 2 _ i).measurable.comp
          ((measurable_harmonic l).comp (measurable_subtype_coe.comp (measurable_pi_apply z)))
      exact ((hm x).mul (hm y)).aestronglyMeasurable
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ i).trans (norm_harmonic_le l _))
        (norm_nonneg _)).trans (by simpa using
          (PiLp.norm_apply_le _ i).trans (norm_harmonic_le l (q y : Amb n)))

/-- The coincident-point value is one under a probability law. -/
theorem corrHarmonic_zero_self {ι : Type*} [MeasurableSpace ι] {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ] (l : ℕ) (x : ι) :
    corrHarmonic μ l 0 x x = 1 := by
  rw [corrHarmonic_zero_integral]
  have he (q : Config ι n) : inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q x : Amb n)) = 1 := by
    rw [real_inner_self_eq_norm_sq, (harmonic_sphere (l := l) hn).2, one_pow]
  rw [show (fun q : Config ι n =>
    inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q x : Amb n))) = fun _ => 1
    from funext he]
  simp

/-- The zero-time correlation is bounded above by one under a probability law. -/
theorem corrHarmonic_zero_le_one {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ] (l : ℕ) (x y : ι) :
    corrHarmonic μ l 0 x y ≤ 1 := by
  rw [corrHarmonic_zero_integral]
  have hm (z : ι) : Measurable (fun q : Config ι n => harmonic l (q z : Amb n)) :=
    (measurable_harmonic l).comp (measurable_subtype_coe.comp (measurable_pi_apply z))
  have hb (q : Config ι n) :
      ‖inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q y : Amb n))‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_harmonic_le l _) (norm_nonneg _)).trans
        (by simpa using norm_harmonic_le l (q y : Amb n)))
  have hi : Integrable (fun q : Config ι n =>
      inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q y : Amb n))) μ :=
    Integrable.of_bound ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hm x).prodMk (hm y))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall hb)
  calc
    _ ≤ ∫ _ : Config ι n, (1 : ℝ) ∂μ :=
      integral_mono hi (integrable_const _) fun q => (le_abs_self _).trans (hb q)
    _ = 1 := by simp

end SigmaModel.PointAxial
