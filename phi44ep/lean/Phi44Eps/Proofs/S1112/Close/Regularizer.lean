module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
public import Phi44Eps.Defs.S10.SignedConfigurations
import Phi44Eps.Proofs.S1112.CutoffData.Cosines
import Phi44Eps.Proofs.S10.Stationary.Heat
import Phi44Eps.Proofs.S10.LocalLimit.HeatLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Gaussian regularization of the close-points weight

For the proof at paper line 4399 we use `∫₀ᴸ exp(-t |x|²) dt` as the
bounded approximation of `|x|⁻²`. Its Fourier representation is a
mixture of finite Gaussian measures. This permits testing the Fourier
form of the flow with the regularized weight.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.ClosePoints

/-- The increasing regularization of the inverse-square weight. -/
def regularizer (L : ℝ) (x : Space) : ℝ := ∫ t in 0..L, Real.exp (-(t * ‖x‖ ^ 2))

/-- The positive Fourier measure of the regularization. -/
def frequencyLaw (L : ℝ) : Measure Space :=
  ((volume.restrict (Icc 0 L)).prod heatLaw).map fun p : ℝ × Space => Real.sqrt p.1 • p.2

instance instCloseFrequencyLawFinite (L : ℝ) : IsFiniteMeasure (frequencyLaw L) := by
  unfold frequencyLaw
  exact Measure.isFiniteMeasure_map _ _

private theorem regularizer_integrable (L : ℝ) (x : Space) :
    IntervalIntegrable (fun t => Real.exp (-(t * ‖x‖ ^ 2))) volume 0 L :=
  (show Continuous (fun t : ℝ => Real.exp (-(t * ‖x‖ ^ 2))) by fun_prop).intervalIntegrable _ _

theorem regularizer_nonneg {L : ℝ} (hL : 0 ≤ L) (x : Space) : 0 ≤ regularizer L x :=
  intervalIntegral.integral_nonneg hL fun _ _ => (Real.exp_pos _).le

theorem regularizer_le {L : ℝ} (hL : 0 ≤ L) (x : Space) : regularizer L x ≤ L := by
  unfold regularizer
  calc _ ≤ ∫ _ in (0 : ℝ)..L, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hL (regularizer_integrable L x) (intervalIntegrable_const) fun t ht =>
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.1 (sq_nonneg _)))
    _ = L := by simp

theorem regularizer_mono {L L' : ℝ} (_hL : 0 ≤ L) (hLL' : L ≤ L') (x : Space) :
    regularizer L x ≤ regularizer L' x := by
  unfold regularizer
  rw [← intervalIntegral.integral_add_adjacent_intervals (regularizer_integrable L x)
    ((show Continuous fun t : ℝ => Real.exp (-(t * ‖x‖ ^ 2)) by fun_prop).intervalIntegrable L L')]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hLL' fun _ _ => (Real.exp_pos _).le)

/-- The scaling inequality at paper line 4399. -/
theorem regularizer_scale {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hr1 : r ≤ 1) (x : Space) :
    regularizer L (r • x) ≤ (r ^ 2)⁻¹ * regularizer L x := by
  unfold regularizer
  simp only [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  simp_rw [show ∀ t : ℝ, -(t * (r ^ 2 * ‖x‖ ^ 2)) = -((t * r ^ 2) * ‖x‖ ^ 2) by intro t; ring]
  rw [intervalIntegral.integral_comp_mul_right (f := fun t => Real.exp (-(t * ‖x‖ ^ 2))) (pow_ne_zero 2 hr.ne'), zero_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (regularizer_mono (by positivity) (mul_le_of_le_one_right hL (by nlinarith)) x) (by positivity)

/-- The Fourier test furnished by this Gaussian mixture. -/
theorem regularizer_eq_fourier {L : ℝ} (hL : 0 ≤ L) (x : Space) :
    ∫ q, Real.cos ⟪q, x⟫ ∂frequencyLaw L = regularizer L x := by
  rw [frequencyLaw, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [integral_prod _ (Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (.of_forall fun p => Real.abs_cos_le_one _))]
  have he (t : ℝ) (ht : t ∈ Icc 0 L) :
      ∫ q, Real.cos ⟪Real.sqrt t • q, x⟫ ∂heatLaw = Real.exp (-(t * ‖x‖ ^ 2)) := by
    have H := CutoffData.integral_heatLaw_cos (Real.sqrt t • x)
    simpa only [real_inner_comm x, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.1] using H
  rw [regularizer, intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc he

/-- Averaging a cosine transform is integration of the regularized weight. -/
theorem average_cosine {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Space} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L) :
    ∫ q, (∫ x, Real.cos ⟪q, f x⟫ ∂μ) ∂frequencyLaw L = ∫ x, regularizer L (f x) ∂μ := by
  have hm : Measurable (fun p : Space × X => Real.cos ⟪p.1, f p.2⟫) :=
    Real.continuous_cos.measurable.comp (continuous_inner.measurable.comp (measurable_fst.prodMk (hf.comp measurable_snd)))
  rw [integral_integral_swap (Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _))]
  simp_rw [regularizer_eq_fourier hL]

/-- The average of the Gaussian multiplier in the displaced terms. -/
theorem frequencyLaw_gauss_bound {L : ℝ} (hL : 0 ≤ L) :
    ∫ q, Real.exp (-‖q‖ ^ 2) ∂frequencyLaw L ≤ 1 := by
  rw [frequencyLaw, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [integral_prod _ (Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (.of_forall fun p => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))]
  have hgauss (t : ℝ) (ht : t ∈ Icc 0 L) :
      ∫ q, Real.exp (-‖Real.sqrt t • q‖ ^ 2) ∂heatLaw = (1 + 4 * t) ^ (-(3 / 2) : ℝ) := by
    have hpos : 0 < (1 / 4 : ℝ) + t := by linarith [ht.1]
    have ht0 : 0 ≤ t := ht.1
    have hpos2 : 0 < 1 + 4 * t := by linarith
    rw [LocalLimit.integral_heatLaw_eq]
    simp only [spaceHeatKernel, one_pow, mul_one, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.1]
    simp_rw [mul_assoc, ← Real.exp_add, show ∀ q : Space, -(‖q‖ ^ 2 / 4) + -(t * ‖q‖ ^ 2) = -(1 / 4 + t) * ‖q‖ ^ 2 by intro q; ring]
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hpos, finrank_euclideanSpace, Fintype.card_fin]
    push_cast
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    have hp := Real.pi_ne_zero
    field_simp
  rw [show (∫ t in Icc 0 L, ∫ q, Real.exp (-‖Real.sqrt t • q‖ ^ 2) ∂heatLaw) =
      ∫ t in Icc 0 L, (1 + 4 * t) ^ (-(3 / 2) : ℝ) from setIntegral_congr_fun measurableSet_Icc hgauss,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  have h1 : (∫ t in (0 : ℝ)..L, (1 + 4 * t) ^ (-(3 / 2) : ℝ)) =
      4⁻¹ * ∫ t in (1 : ℝ)..(4 * L + 1), t ^ (-(3 / 2) : ℝ) := by
    simp_rw [show ∀ t : ℝ, 1 + 4 * t = 4 * t + 1 by intro t; ring]
    simpa using intervalIntegral.integral_comp_mul_add (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (a := 0) (b := L) (c := 4) (by norm_num) 1
  rw [h1, integral_rpow (Or.inr ⟨by norm_num, by rw [uIcc_of_le (by linarith)]; simp⟩)]
  norm_num
  have h0 := Real.rpow_nonneg (show 0 ≤ 4 * L + 1 by linarith) (-(1 / 2 : ℝ))
  linarith

/-- The first moment of every finite mixture of the Gaussian laws exists. -/
theorem frequencyLaw_norm_integrable {L : ℝ} :
    Integrable (fun q : Space => ‖q‖) (frequencyLaw L) := by
  have hi : Integrable (fun q : Space => ‖q‖) heatLaw :=
    (FixedStationary.heat_polyConv _ continuous_norm ⟨1, 1, fun q => by simp⟩).1
  rw [frequencyLaw, integrable_map_measure continuous_norm.aestronglyMeasurable (by fun_prop : Measurable (fun p : ℝ × Space => Real.sqrt p.1 • p.2)).aemeasurable]
  have hs : Integrable (fun t : ℝ => Real.sqrt t) (volume.restrict (Icc 0 L)) :=
    Real.continuous_sqrt.continuousOn.integrableOn_compact isCompact_Icc
  have hprod := hs.mul_prod hi
  exact hprod.congr (.of_forall fun p => by simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p.1)])

/-- The regularizer is measurable as an integral of bounded cosines. -/
theorem measurable_regularizer {L : ℝ} (hL : 0 ≤ L) : Measurable (regularizer L) := by
  change Measurable (fun x => regularizer L x)
  simp_rw [← regularizer_eq_fourier hL]
  exact (show StronglyMeasurable fun p : Space × Space => Real.cos ⟪p.1, p.2⟫ by
    exact (show Continuous fun p : Space × Space => Real.cos ⟪p.1, p.2⟫ by fun_prop).stronglyMeasurable).integral_prod_left'.measurable

theorem integrable_regularizer {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Space} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L) : Integrable (fun x => regularizer L (f x)) μ :=
  Integrable.of_bound ((measurable_regularizer hL).comp hf).aestronglyMeasurable L
    (.of_forall fun x => by rw [Real.norm_of_nonneg (regularizer_nonneg hL _)]; exact regularizer_le hL _)

private theorem regularizer_formula {x : Space} (hx : x ≠ 0) (L : ℝ) :
    regularizer L x = (1 - Real.exp (-(L * ‖x‖ ^ 2))) / ‖x‖ ^ 2 := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  unfold regularizer
  simp_rw [show ∀ t : ℝ, -(t * ‖x‖ ^ 2) = t * (-‖x‖ ^ 2) by intro t; ring]
  rw [intervalIntegral.integral_comp_mul_right (f := Real.exp) (neg_ne_zero.mpr hn), zero_mul, integral_exp, Real.exp_zero, smul_eq_mul]
  rw [show L * -‖x‖ ^ 2 = -(L * ‖x‖ ^ 2) by ring]
  field_simp
  ring

/-- The limit includes the infinite value at coincidence. -/
theorem iSup_regularizer (x : Space) :
    (⨆ k : ℕ, ENNReal.ofReal (regularizer k x)) = (‖x‖ₑ ^ 2)⁻¹ := by
  have hm : Monotone fun k : ℕ => ENNReal.ofReal (regularizer k x) := fun i j hij =>
    ENNReal.ofReal_le_ofReal (regularizer_mono (by positivity) (by exact_mod_cast hij) x)
  apply tendsto_nhds_unique (tendsto_atTop_iSup hm)
  by_cases hx : x = 0
  · subst hx
    simpa [regularizer, Function.comp_def] using ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop
  · have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
    have he : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) * ‖x‖ ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
    have hlim := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := (1 : ℝ))).sub he).div_const (‖x‖ ^ 2))
    simp only [sub_zero, one_div, ENNReal.ofReal_inv_of_pos hpos] at hlim
    have hh : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hh] at hlim
    simpa only [regularizer_formula hx] using hlim

/-- Monotone convergence for the regularized estimates. -/
theorem lintegral_inv_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Space} (hf : Measurable f) {B : ℝ} (hb : ∀ L : ℝ, 0 ≤ L → ∫ x, regularizer L (f x) ∂μ ≤ B) :
    ∫⁻ x, (‖f x‖ₑ ^ 2)⁻¹ ∂μ ≤ ENNReal.ofReal B := by
  simp_rw [← iSup_regularizer]
  rw [lintegral_iSup (f := fun k x => ENNReal.ofReal (regularizer k (f x))) (fun k => ((measurable_regularizer (Nat.cast_nonneg k)).comp hf).ennreal_ofReal)
    (fun i j hij x => ENNReal.ofReal_le_ofReal (regularizer_mono (by positivity) (by exact_mod_cast hij) (f x)))]
  apply iSup_le
  intro k
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_regularizer hf (Nat.cast_nonneg k))
    (.of_forall fun x => regularizer_nonneg (Nat.cast_nonneg k) (f x))]
  exact ENNReal.ofReal_le_ofReal (hb _ (Nat.cast_nonneg k))

end Phi44Eps.Proofs.ClosePoints
