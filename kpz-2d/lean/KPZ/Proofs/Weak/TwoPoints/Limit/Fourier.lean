module

public import KPZ.Defs.MatrixMeasurements
import KPZ.Proofs.Foundations.LinearField.Torus
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec08.RemovalRatio.Periodized
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.GaussianKernels

/-!
# Paper 1, Remark 6.7: the Fourier series of the periodised heat kernel

For `0 < l < ∞` and `t > 0`, with `k_m = 2π m / l` (`angularFrequency l m`),
`p^l_t(x) = l⁻² ∑_m e^{-t |k_m|²/2} cos(k_m · x)`.
The coefficients are computed by unfolding the cell integral of the periodisation to the plane
and the Gaussian transform `KPZ.Foundations.LinearField.heat_transform`; the series converges by
Fourier inversion on the torus (`KPZ.Foundations.LinearField.hasSum_character_of_summable`).
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Weak.TwoPoints.LimitAux

open Foundations.LinearField

/-- `∫_{cell} p^l_t g = ∫ p_t g` for a bounded measurable periodic `g` (the argument of
`KPZ.NormalizedTest.cell_heat_integral`, at every positive time). -/
theorem cell_heat_integral_real {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t)
    {g : Plane → ℝ} (hm : Measurable g) (hg : IsPeriodic l g)
    {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    (∫ x in cell l, periodize l (heatKernel t) x * g x) = ∫ x, heatKernel t x * g x := by
  let k := heatKernel t
  let w := periodize l k
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hw := (freeHeat_periodized_spatial ha ht).1.continuous.measurable
  have hw₀ (x : Plane) := (freeHeat_periodized_pos ha ht x).le
  have hk₀ (x : Plane) := (Foundations.HeightHeat.kernel_pos ht x).le
  have hki : Integrable k := KPZ.integrable_heatKernel ht
  have hwi : IntegrableOn w (cell l) := by
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hn (x : Plane) : ‖w x‖ₑ = ENNReal.ofReal (w x) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hw₀ x)]
    simp_rw [hn]
    simpa only [sub_zero] using
      (show (∫⁻ y in cell l, ENNReal.ofReal (w (y - 0))) < ⊤ by
        rw [Contraction.periodicHeat_mass hl hlt ht]; exact ENNReal.one_lt_top)
  have hi {f : Plane → ℝ} {μ : Measure Plane} (hf : Integrable f μ)
      (hf₀ : ∀ x, 0 ≤ f x) : Integrable (fun x => f x * g x) μ := by
    refine (hf.mul_const B).mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₀ x)]
    exact mul_le_mul_of_nonneg_left (hb x) (hf₀ x)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi hki hk₀),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi hwi hw₀)]
  have he (f : Plane → ℝ≥0∞) (hf : Measurable f)
      (hp : ∀ (x : Plane) (β : lattice l), f (x + β) = f x) :
      (∫⁻ x, ENNReal.ofReal (k x) * f x) = ∫⁻ x in cell l, ENNReal.ofReal (w x) * f x := by
    rw [← Removal.ratio_lintegral_periodized_mul hl
      (show Measurable k from by unfold k heatKernel; fun_prop).ennreal_ofReal hf hp]
    congr 1
    funext x
    rw [moments_periodizeENN_ofReal l hk₀ (freeHeat_summable ha ht x)]
    rfl
  change (ENNReal.toReal (∫⁻ x in cell l, ENNReal.ofReal (w x * g x)) -
    ENNReal.toReal (∫⁻ x in cell l, ENNReal.ofReal (-(w x * g x)))) =
    ENNReal.toReal (∫⁻ x, ENNReal.ofReal (k x * g x)) -
    ENNReal.toReal (∫⁻ x, ENNReal.ofReal (-(k x * g x)))
  have hkf (x : Plane) (a : ℝ) : ENNReal.ofReal (k x * a) = _ := ENNReal.ofReal_mul (hk₀ x)
  have hwf (x : Plane) (a : ℝ) : ENNReal.ofReal (w x * a) = _ := ENNReal.ofReal_mul (hw₀ x)
  simp_rw [← mul_neg, hkf, hwf]
  rw [he _ hm.ennreal_ofReal (fun x β => congrArg ENNReal.ofReal (hg β β.property x)),
    he (fun x => ENNReal.ofReal (-g x)) (show Measurable (fun x => -g x) from hm.neg).ennreal_ofReal
      (fun x β => congrArg (fun y => ENNReal.ofReal (-y)) (hg β β.property x))]

/-- Characters of the dual lattice are one on the lattice (copied from
`KPZ.Foundations.LinearField`, where it is private). -/
private theorem lattice_character_one (l : ℝ≥0∞) (m : Fin 2 → ℤ) {a : Plane} (ha : a ∈ lattice l)
    (hl : l.toReal ≠ 0) : character (angularFrequency l m) a = 1 := by
  obtain ⟨n, rfl⟩ := ha
  have he : ⟪angularFrequency l m,
      l.toReal • WithLp.toLp 2 (fun i => (n i : ℝ))⟫_ℝ =
      (2 * Real.pi) * ((∑ i, m i * n i : ℤ) : ℝ) := by
    simp only [angularFrequency, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Int.cast_sum, Int.cast_mul]
    rw [← mul_assoc, show l.toReal * (2 * Real.pi / l.toReal) = 2 * Real.pi by field_simp]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [character, he]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [show (2 * (Real.pi : ℂ) * (↑(∑ i, m i * n i : ℤ) : ℂ)) * Complex.I =
    (↑(∑ i, m i * n i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

private theorem character_periodic {l : ℝ≥0∞} (hl : l.toReal ≠ 0) (m : Fin 2 → ℤ) {a : Plane}
    (ha : a ∈ lattice l) (x : Plane) :
    character (-angularFrequency l m) (x + a) = character (-angularFrequency l m) x := by
  rw [character_add_right, ← frequency_neg, lattice_character_one l (-m) ha hl, mul_one]

private theorem character_re_eq (k x : Plane) : (character k x).re = Real.cos ⟪k, x⟫_ℝ :=
  Complex.exp_ofReal_mul_I_re _

private theorem character_im_eq (k x : Plane) : (character k x).im = Real.sin ⟪k, x⟫_ℝ :=
  Complex.exp_ofReal_mul_I_im _

/-- `|k_m|² = (2π/l)² (m₀² + m₁²)`. -/
theorem norm_frequency_sq (l : ℝ≥0∞) (m : Fin 2 → ℤ) :
    ‖angularFrequency l m‖ ^ 2 =
      (2 * Real.pi / l.toReal) ^ 2 * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) := by
  rw [angularFrequency, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The Gaussian weights `e^{-t |k_m|²/2}` are summable over `ℤ²`. -/
theorem summable_heat_weight {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {t : ℝ} (ht : 0 < t) :
    Summable (fun m : Fin 2 → ℤ => Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2)) := by
  set b := t * (2 * Real.pi / l.toReal) ^ 2 / 2 with hb
  have hb0 : 0 < b := by
    have : 0 < 2 * Real.pi / l.toReal := by
      rcases lt_or_gt_of_ne hl with h | h
      · exact absurd ENNReal.toReal_nonneg (not_le.2 h)
      · positivity
    positivity
  let g : ℤ → ℝ := fun k => Real.exp (-b * (k : ℝ) ^ 2)
  have hg := summable_int_gaussian hb0
  have hprod : Summable (fun p : ℤ × ℤ => g p.1 * g p.2) :=
    hg.mul_of_nonneg hg (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have he (m : Fin 2 → ℤ) : Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2) =
      g (m 0) * g (m 1) := by
    simp only [g, ← Real.exp_add, norm_frequency_sq, hb]
    congr 1
    ring
  simp_rw [he]
  exact (finTwoArrowEquiv ℤ).summable_iff.mpr hprod

/-- The Fourier coefficients of the periodised heat kernel. -/
private theorem coeff_periodize_heat {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t)
    (m : Fin 2 → ℤ) :
    (∫ x in cell l, (periodize l (heatKernel t) x : ℂ) * character (-angularFrequency l m) x) =
      (Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2) : ℂ) := by
  rw [← heat_transform ht]
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  set k := angularFrequency l m
  have hw := (freeHeat_periodized_spatial ha ht).1.continuous
  have hw₀ (x : Plane) := (freeHeat_periodized_pos ha ht x).le
  have hk₀ (x : Plane) := (Foundations.HeightHeat.kernel_pos ht x).le
  have hwi : IntegrableOn (periodize l (heatKernel t)) (cell l) := by
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hn (x : Plane) : ‖periodize l (heatKernel t) x‖ₑ =
        ENNReal.ofReal (periodize l (heatKernel t) (x - 0)) := by
      rw [sub_zero, ← ofReal_norm, Real.norm_of_nonneg (hw₀ x)]
    simp_rw [hn]
    rw [Contraction.periodicHeat_mass hl hlt ht]
    exact ENNReal.one_lt_top
  have hki : Integrable (heatKernel t) := KPZ.integrable_heatKernel ht
  have hχ := continuous_character (-k)
  have hint {f : Plane → ℝ} {μ : Measure Plane} (hf : Integrable f μ) (hfc : Continuous f)
      (hf₀ : ∀ x, 0 ≤ f x) : Integrable (fun x => (f x : ℂ) * character (-k) x) μ := by
    refine hf.mono' ((Complex.continuous_ofReal.comp hfc).mul hχ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_character, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf₀ x)]
  have hcont : Continuous (heatKernel t) := by unfold heatKernel; fun_prop
  have h1 := hint hwi hw hw₀
  have h2 := hint hki hcont hk₀
  have hper (f : ℂ → ℝ) (x : Plane) (a : Plane) (ha' : a ∈ lattice l) :
      f (character (-k) (x + a)) = f (character (-k) x) := by
    rw [character_periodic ha m ha']
  have hbd (f : ℂ → ℝ) (hf : ∀ z : ℂ, |f z| ≤ ‖z‖) (x : Plane) : |f (character (-k) x)| ≤ 1 :=
    (hf _).trans (norm_character _ _).le
  apply Complex.ext
  · have e1 := integral_re h1
    have e2 := integral_re h2
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at e1 e2
    rw [← e1, ← e2]
    exact cell_heat_integral_real hl hlt ht (Complex.continuous_re.comp hχ).measurable
      (fun a ha' x => hper Complex.re x a ha') (hbd Complex.re Complex.abs_re_le_norm)
  · have e1 := integral_im h1
    have e2 := integral_im h2
    simp only [RCLike.im_to_complex, Complex.im_ofReal_mul] at e1 e2
    rw [← e1, ← e2]
    exact cell_heat_integral_real hl hlt ht (Complex.continuous_im.comp hχ).measurable
      (fun a ha' x => hper Complex.im x a ha') (hbd Complex.im Complex.abs_im_le_norm)

/-- **The Fourier series of the periodised heat kernel**:
`p^l_t(x) = l⁻² ∑_m e^{-t |k_m|²/2} cos(k_m · x)`. -/
theorem hasSum_periodize_heat {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {t : ℝ} (ht : 0 < t)
    (x : Plane) :
    HasSum (fun m : Fin 2 → ℤ => (l.toReal ^ 2)⁻¹ *
        Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2) * Real.cos ⟪angularFrequency l m, x⟫_ℝ)
      (periodize l (heatKernel t) x) := by
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  let c : (Fin 2 → ℤ) → ℂ := fun m =>
    (((l.toReal ^ 2)⁻¹ * Real.exp (-t * ‖angularFrequency l m‖ ^ 2 / 2) : ℝ) : ℂ)
  have hc : Summable c :=
    Complex.summable_ofReal.mpr ((summable_heat_weight ha ht).mul_left _)
  have hcont : Continuous (fun x => (periodize l (heatKernel t) x : ℂ)) :=
    Complex.continuous_ofReal.comp (freeHeat_periodized_spatial ha ht).1.continuous
  have h := hasSum_character_of_summable hl hlt hcont
    (fun a ha' y => congrArg Complex.ofReal (WeightAux.periodize_add_lattice l _ y ha')) c hc
    (fun m => by
      rw [coeff_periodize_heat hl hlt ht m]
      simp only [c, Complex.ofReal_mul]) x
  have hre := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun m => ?_
  simp only [c, Complex.re_ofReal_mul, character_re_eq]

end KPZ.Weak.TwoPoints.LimitAux
