module

public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import KPZ.Proofs.Common.HeatAverages
import KPZ.Proofs.Foundations.Flow.Weak.HeatTaylor
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Contraction
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Time
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The initial heat derivative

The deterministic heat step in (2.6) has a first-order expansion. The Gaussian Taylor estimate
bounds the error uniformly in the initial position.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Laplacian Topology

namespace KPZ.HelfferSjostrand.Source

open Foundations.HeightHeat

private theorem heatAverage_gaussian {t : ℝ} (ht : 0 < t) (f : Plane → ℝ) (x : Plane) :
    heatAverage t f x = ∫ z, f (x + Real.sqrt t • z) ∂stdGaussian Plane := by
  rw [heatAverage_scaled ht, ← heatKernel_one_withDensity,
    integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [ENNReal.toReal_ofReal (kernel_pos (by norm_num : (0 : ℝ) < 1) z).le, smul_eq_mul]
  · exact (contDiff_heatKernel 1).continuous.measurable.ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-- Uniform error in the first-order heat expansion used in (2.6). -/
private theorem heat_step_error {f : Plane → ℝ} (hf : ContDiff ℝ 3 f)
    {B M : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    {t : ℝ} (ht : 0 < t) (x : Plane) :
    |t⁻¹ * (heatAverage t f x - f x) - Δ f x / 2| ≤
      (M * (∫ z : Plane, ‖z‖ ^ 3 ∂stdGaussian Plane) / 2) * Real.sqrt t := by
  have H := Foundations.flowWeak_heat_taylor hf hB hM x (Real.sqrt_pos.mpr ht)
  dsimp only at H
  rw [Real.sq_sqrt ht.le, ← heatAverage_gaussian ht, Real.norm_eq_abs] at H
  calc
    _ = |t⁻¹ * (heatAverage t f x - f x - t / 2 * Δ f x)| := by
      congr 1
      field_simp
    _ = t⁻¹ * |heatAverage t f x - f x - t / 2 * Δ f x| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
    _ ≤ t⁻¹ * (M * (∫ z : Plane, ‖z‖ ^ 3 ∂stdGaussian Plane) * Real.sqrt t ^ 3 / 2) :=
      mul_le_mul_of_nonneg_left H (inv_nonneg.mpr ht.le)
    _ = _ := by
      rw [pow_succ, Real.sq_sqrt ht.le]
      field_simp

/-- The initial heat derivative can be integrated against a finite measure with a bounded test. -/
private theorem integrated_heat_step {μ : Measure Plane} [IsFiniteMeasure μ]
    {f b : Plane → ℝ} (hf : ContDiff ℝ 3 f) {B M A : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    (hb : Measurable b) (hA : ∀ x, ‖b x‖ ≤ A)
    (hΔ : Integrable (fun x => b x * (Δ f x / 2)) μ) :
    Tendsto (fun t : ℝ => t⁻¹ * ((∫ x, b x * heatAverage t f x ∂μ) - ∫ x, b x * f x ∂μ))
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ x, b x * (Δ f x / 2) ∂μ)) := by
  let L : Filter ℝ := 𝓝[Set.Ioi 0] 0
  let Q (t : ℝ) (x : Plane) := t⁻¹ * (b x * heatAverage t f x - b x * f x)
  let R (t : ℝ) (x : Plane) := Q t x - b x * (Δ f x / 2)
  let K := M * (∫ z : Plane, ‖z‖ ^ 3 ∂stdGaussian Plane) / 2
  have ht : ∀ᶠ t in L, 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t in L, t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hK : 0 ≤ K := div_nonneg
    (mul_nonneg ((norm_nonneg _).trans (hM 0)) (integral_nonneg fun _ => by positivity))
    (by norm_num)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hbound (t : ℝ) (ht : 0 < t) (x : Plane) : ‖R t x‖ ≤ (A * K) * Real.sqrt t := by
    have he : R t x = b x * (t⁻¹ * (heatAverage t f x - f x) - Δ f x / 2) := by
      unfold R Q
      ring
    rw [he, norm_mul, Real.norm_eq_abs (t⁻¹ * (heatAverage t f x - f x) - Δ f x / 2),
      mul_assoc]
    exact mul_le_mul (hA x) (heat_step_error hf hB hM ht x)
      (abs_nonneg _) hA₀
  have hI {g : Plane → ℝ} (hg : Measurable g) (hgB : ∀ x, ‖g x‖ ≤ B) :
      Integrable (fun x => b x * g x) μ :=
    Integrable.of_bound (hb.mul hg).aestronglyMeasurable (A * B) (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul (hA x) (hgB x) (norm_nonneg _) hA₀)
  have hi := hI hf.continuous.measurable hB
  have htI (t : ℝ) (ht : 0 < t) : Integrable (fun x => b x * heatAverage t f x) μ :=
    hI (measurable_heatAverage t hf.continuous.measurable) (fun x => by
      simpa only [Real.norm_eq_abs] using heatAverage_abs_bound hf.continuous.measurable
        (fun y => (Real.norm_eq_abs _).symm.trans_le (hB y)) ht x)
  have hQ (t : ℝ) (ht : 0 < t) : Integrable (Q t) μ := ((htI t ht).sub hi).const_mul t⁻¹
  have hR (t : ℝ) (ht : 0 < t) : Integrable (R t) μ := (hQ t ht).sub hΔ
  have hz : Tendsto (fun t => ∫ x, R t x ∂μ) L (𝓝 0) := by
    rw [← integral_zero (α := Plane) (G := ℝ) (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => A * K)
      (ht.mono fun t ht => (hR t ht).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [ht, hsmall] with t ht ht'
      exact ae_of_all _ fun x => (hbound t ht x).trans
        (mul_le_of_le_one_right (mul_nonneg hA₀ hK) (Real.sqrt_le_one.mpr ht'.le))
    · refine ae_of_all _ fun x => ?_
      refine squeeze_zero_norm' (a := fun t => (A * K) * Real.sqrt t)
        (ht.mono fun t ht => hbound t ht x) ?_
      simpa only [Real.sqrt_zero, mul_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.const_mul (A * K)
          |>.mono_left (show L ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hlim := hz.add tendsto_const_nhds (b := ∫ x, b x * (Δ f x / 2) ∂μ)
  rw [zero_add] at hlim
  refine hlim.congr' (ht.mono fun t ht => ?_)
  dsimp only [R]
  rw [integral_sub (hQ t ht) hΔ, sub_add_cancel]
  unfold Q
  rw [integral_const_mul, integral_sub (htI t ht) hi]

/-- Half the Laplacian of a twice continuously differentiable function is continuous. -/
public theorem continuous_half_laplacian {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun y => Δ f y / 2) := by
  let b := stdOrthonormalBasis ℝ Plane
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  exact (continuous_finsetSum _ fun i _ =>
    (continuous_eval_const ![b i, b i]).comp
      (hf.continuous_iteratedFDeriv (by norm_num))).div_const 2

/-- At positive time the time derivative of the heat average is the heat average of half the
Laplacian of the initial function. -/
public theorem heat_time_laplacian {s : ℝ} (hs : 0 < s) {f : Plane → ℝ}
    (hf : ContDiff ℝ 3 f) {B M D : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    (hD : ∀ x, ‖Δ f x / 2‖ ≤ D) (x : Plane) :
    HasDerivAt (fun r => heatAverage r f x) (heatAverage s (fun y => Δ f y / 2) x) s := by
  let k (y : Plane) := x + Real.sqrt s • y
  let μ := (stdGaussian Plane).map k
  have hk : Measurable k := by unfold k; fun_prop
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
  have hLap := continuous_half_laplacian (hf.of_le (by norm_num))
  have hav (g : Plane → ℝ) (hg : Measurable g) : ∫ y, g y ∂μ = heatAverage s g x := by
    rw [integral_map hk.aemeasurable hg.aestronglyMeasurable, heatAverage_gaussian hs]
  have hB' (y : Plane) : |f y| ≤ B := (Real.norm_eq_abs _).symm.trans_le (hB y)
  have hI := Integrable.of_bound (μ := μ) hLap.aestronglyMeasurable D (ae_of_all _ hD)
  have H' := integrated_heat_step (μ := μ) (b := fun _ => 1) hf hB hM
    measurable_const (A := 1) (fun _ => norm_one.le) (by simpa only [one_mul] using hI)
  simp only [one_mul] at H'
  rw [hav f hf.continuous.measurable, hav _ hLap.measurable] at H'
  have hdiff := heatAverage_time_deriv hs hf.continuous.measurable hB' x
  apply hdiff.congr_deriv
  apply tendsto_nhds_unique hdiff.tendsto_slope_zero_right
  refine H'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
  change 0 < t at ht
  rw [hav _ (measurable_heatAverage t hf.continuous.measurable),
    heatAverage_comp hf.continuous.measurable hB' hs ht, smul_eq_mul]

/-- The initial heat derivative under a fixed Gaussian average with a bounded test. -/
public theorem weighted_heat_average_step {s : ℝ} (hs : 0 < s) {f b : Plane → ℝ}
    (hf : ContDiff ℝ 3 f) {B M A D : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M)
    (hb : Measurable b) (hA : ∀ x, ‖b x‖ ≤ A)
    (hD : ∀ x, ‖Δ f x / 2‖ ≤ D) (x : Plane) :
    Tendsto (fun t : ℝ => t⁻¹ * (heatAverage s (fun y => b y * heatAverage t f y) x -
      heatAverage s (fun y => b y * f y) x)) (𝓝[Set.Ioi 0] 0)
      (𝓝 (heatAverage s (fun y => b y * (Δ f y / 2)) x)) := by
  let k (y : Plane) := x + Real.sqrt s • y
  let μ := (stdGaussian Plane).map k
  have hk : Measurable k := by unfold k; fun_prop
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2
    inferInstance
  have hLap : Continuous (fun y => Δ f y / 2) := by
    let e := stdOrthonormalBasis ℝ Plane
    simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_eval_const ![e i, e i]).comp
        (hf.continuous_iteratedFDeriv (by norm_num))).div_const 2
  have hav (g : Plane → ℝ) (hg : Measurable g) : ∫ y, g y ∂μ = heatAverage s g x := by
    rw [integral_map hk.aemeasurable hg.aestronglyMeasurable, heatAverage_gaussian hs]
  have hI : Integrable (fun y => b y * (Δ f y / 2)) μ :=
    Integrable.of_bound (hb.mul hLap.measurable).aestronglyMeasurable (A * D)
      (ae_of_all _ fun y => by
        rw [norm_mul]
        exact mul_le_mul (hA y) (hD y) (norm_nonneg _) ((norm_nonneg _).trans (hA 0)))
  have H := integrated_heat_step hf hB hM hb hA hI
  rw [hav (fun y => b y * f y) (hb.mul hf.continuous.measurable),
    hav (fun y => b y * (Δ f y / 2)) (hb.mul hLap.measurable)] at H
  refine H.congr' (Eventually.of_forall fun t => ?_)
  rw [hav (fun y => b y * heatAverage t f y)
    (hb.mul (measurable_heatAverage t hf.continuous.measurable))]

end KPZ.HelfferSjostrand.Source
