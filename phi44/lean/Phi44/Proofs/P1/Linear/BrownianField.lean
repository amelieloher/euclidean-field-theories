module

public import Phi44.Defs.P1b.Dynamics
import Phi44.Proofs.P1.Linear.GaussianMoment
import Phi44.Proofs.P1.Linear.HilbertRealization
public import Phi44.Proofs.P1.Linear.Isonormal
import Phi44.Proofs.P1.Linear.Kolmogorov
import Phi44.Proofs.P1.Linear.NoiseIncrements
import Phi44.Proofs.P1.Linear.NoiseKernel
import Phi44.Proofs.P1.Linear.NoiseTime
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A weakly continuous primitive of continuum white noise
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace Phi44.Proofs.Linear

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
  (A : Lp ℝ 2 continuumNoiseIntensity →ₗᵢ[ℝ] Lp ℝ 2 P)

private noncomputable def bridgeRandom (b : HilbertBasis ι ℝ RegularizedFrequency) (u : ℝ) :
    Lp RegularizedFrequency 2 P :=
  (hilbertRealization b (A.toContinuousLinearMap.comp (bridgeNoiseOperator u)) (by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    exact bridgeNoiseOperator_summable b u)).choose

private theorem bridgeRandom_project (b : HilbertBasis ι ℝ RegularizedFrequency) (u : ℝ)
    (f : RegularizedFrequency) :
    (fun ω => ⟪f, bridgeRandom A b u ω⟫_ℝ) =ᵐ[P] fun ω => A (bridgeNoiseOperator u f) ω := by
  have hh := (hilbertRealization b (A.toContinuousLinearMap.comp (bridgeNoiseOperator u)) (by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    exact bridgeNoiseOperator_summable b u)).choose_spec.2 f
  change (innerSL ℝ f).compLpL 2 P (bridgeRandom A b u) = A (bridgeNoiseOperator u f) at hh
  have h := (innerSL ℝ f).coeFn_compLpL (bridgeRandom A b u)
  rw [hh] at h
  exact h.symm

private theorem bridgeRandom_proj_increment (b : HilbertBasis ι ℝ RegularizedFrequency)
    (hA : ∀ x, HasLaw (A x) (gaussianReal 0 (‖x‖ ^ 2).toNNReal) P)
    (u v : ℝ) (f : RegularizedFrequency) :
    HasLaw (fun ω => ⟪f, bridgeRandom A b u ω - bridgeRandom A b v ω⟫_ℝ)
      (gaussianReal 0 (‖bridgeNoiseOperator u f - bridgeNoiseOperator v f‖ ^ 2).toNNReal) P := by
  apply (hA (bridgeNoiseOperator u f - bridgeNoiseOperator v f)).congr
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (A (bridgeNoiseOperator u f)) (A (bridgeNoiseOperator v f)),
    bridgeRandom_project A b u f, bridgeRandom_project A b v f] with ω hsub hU hV
  simp only [inner_sub_right, hU, hV, hsub, Pi.sub_apply]

private noncomputable def totalVariance (b : HilbertBasis ι ℝ RegularizedFrequency) : ℝ :=
  ∑' i, ‖reconstructedLp (b i)‖ ^ 2

private theorem bridgeRandom_fourth {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ RegularizedFrequency)
    (hA : ∀ x, HasLaw (A x) (gaussianReal 0 (‖x‖ ^ 2).toNNReal) P)
    {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    ∫⁻ ω, edist (bridgeRandom A b u ω) (bridgeRandom A b v ω) ^ (4 : ℝ) ∂P ≤
      ENNReal.ofReal ((standardFourth * totalVariance b ^ 2) * |u - v| ^ (2 : ℕ)) := by
  let V (i : ι) := (‖bridgeNoiseOperator u (b i) - bridgeNoiseOperator v (b i)‖ ^ 2).toNNReal
  have hV (i : ι) : (V i : ℝ) ≤ |u - v| * ‖reconstructedLp (b i)‖ ^ 2 := by
    simpa only [V, Real.coe_toNNReal _ (sq_nonneg _)] using bridgeNoiseOperator_increment hu hv (b i)
  have hsum : Summable (fun i => (V i : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => NNReal.coe_nonneg _) hV
      ((reconstructedLp_summable b).mul_left _)
  have hbound := hsum.tsum_le_tsum hV ((reconstructedLp_summable b).mul_left |u - v|)
  rw [tsum_mul_left] at hbound
  obtain ⟨C, hC, rfl, hI, hi⟩ :=
    hilbert_gaussian_fourth_bound b _ V hsum (fun i => bridgeRandom_proj_increment A b hA u v (b i))
  have he (ω : Ω) : edist (bridgeRandom A b u ω) (bridgeRandom A b v ω) ^ (4 : ℝ) =
      ENNReal.ofReal (‖bridgeRandom A b u ω - bridgeRandom A b v ω‖ ^ 4) := by
    rw [edist_dist, dist_eq_norm, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal (hi.trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (tsum_nonneg fun _ => NNReal.coe_nonneg _) hbound 2) hC).trans_eq ?_
  unfold totalVariance
  ring

private theorem bridgeNoiseOperator_zero (f : RegularizedFrequency) :
    bridgeNoiseOperator 0 f = 0 := by
  have ht : ∀ᵐ r ∂noiseTimeMeasure, bridgeTimeTest 0 r = 0 := by
    have hne : ∀ᵐ r ∂noiseTimeMeasure, r ≠ 0 := by
      rw [ae_iff]
      apply measure_mono_null (t := ({0} : Set ℝ))
      · exact fun r hr => not_not.mp hr
      · simp [noiseTimeMeasure]
    filter_upwards [hne] with r hr
    simp [bridgeTimeTest, hr]
  have hne : ∀ᵐ p ∂continuumNoiseIntensity, bridgeTimeTest 0 p.1 = 0 := by
    change ∀ᵐ p ∂noiseTimeMeasure.prod volume, bridgeTimeTest 0 p.1 = 0
    exact (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × Space => bridgeTimeTest 0 p.1 = 0)
      (measurableSet_eq_fun ((bridgeTimeTest_measurable 0).comp measurable_fst) measurable_const)).mpr
      (ht.mono fun _ hr => ae_of_all _ fun _ => hr)
  apply Lp.ext
  filter_upwards [bridgeNoiseOperator_ae 0 f, hne, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := continuumNoiseIntensity)]
    with p hp hzero hLp
  simp only [hp, hzero, zero_mul, hLp, Pi.zero_apply]

/-- Continuum white noise has a primitive with continuous tempered-distribution tests. -/
public theorem exists_whiteNoisePrimitive [IsProbabilityMeasure P]
    (hA : ∀ x, HasLaw (A x) (gaussianReal 0 (‖x‖ ^ 2).toNNReal) P) :
    ∃ B : ℝ → Ω → RealDistribution, (∀ ω f, Continuous (fun t => B t ω f)) ∧ (∀ ω, B 0 ω = 0) ∧
      ∀ t, 0 ≤ t → ∀ f, (fun ω => B t ω f) =ᵐ[P] noiseFromIsonormal A (timeTestFn t f) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  borelize (↥RegularizedFrequency)
  obtain ⟨ι, _, ⟨b⟩⟩ := realHilbertBasis_countable RegularizedFrequency
  let X (s : Fin 1 → ℝ) : Ω → RegularizedFrequency := ⇑(bridgeRandom A b (s 0))
  let M := standardFourth * totalVariance b ^ 2
  have hM : 0 ≤ M := mul_nonneg standardFourth_nonneg (sq_nonneg _)
  have hm (s : Fin 1 → ℝ) : Measurable (X s) := (Lp.stronglyMeasurable (bridgeRandom A b (s 0))).measurable
  have hbound (s : Fin 1 → ℝ) (hs : s ∈ Icc 0 1) (t : Fin 1 → ℝ) (ht : t ∈ Icc 0 1) :
      ∫⁻ ω, edist (X s ω) (X t ω) ^ (4 : ℝ) ∂P ≤ ENNReal.ofReal (M * dist s t ^ ((1 : ℝ) + 1)) := by
    have he : |s 0 - t 0| = dist s t := by
      have hs' : s = fun _ => s 0 := funext fun i => congrArg s (Subsingleton.elim i 0)
      have ht' : t = fun _ => t 0 := funext fun i => congrArg t (Subsingleton.elim i 0)
      nth_rw 2 [hs', ht']
      rw [dist_pi_const, Real.dist_eq]
    simpa only [X, M, he, show (1 : ℝ) + 1 = 2 from by norm_num, Real.rpow_two] using
      bridgeRandom_fourth A b hA (show s 0 ∈ Icc 0 1 from ⟨hs.1 0, hs.2 0⟩)
        (show t 0 ∈ Icc 0 1 from ⟨ht.1 0, ht.2 0⟩)
  obtain ⟨Y, _, hYae, hY⟩ := kolmogorovModification hm (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 1) hM (by simpa only [Nat.cast_one] using hbound)
  let c (t : ℝ) := compactNoiseTime (max 0 t)
  let S (t : ℝ) (ω : Ω) := (1 + max 0 t) • Y (fun _ => c t) ω - Y 0 ω
  let B (t : ℝ) (ω : Ω) : RealDistribution := (innerSL ℝ (S t ω)).comp regularizedTest
  have hcy (t : ℝ) : (fun _ : Fin 1 => c t) ∈ Icc 0 1 := by
    have hh := compactNoiseTime_mem (le_max_left 0 t)
    exact ⟨fun _ => hh.1, fun _ => hh.2⟩
  have hc : Continuous c := by
    unfold c compactNoiseTime
    apply Continuous.div (continuous_const.max continuous_id)
      (continuous_const.add (continuous_const.max continuous_id))
      (fun t => (add_pos_of_pos_of_nonneg zero_lt_one (le_max_left 0 t)).ne')
  have hS (ω : Ω) : Continuous (fun t => S t ω) :=
    ((continuous_const.add (continuous_const.max continuous_id)).smul
      ((hY ω).comp_continuous (continuous_pi (fun _ => hc)) hcy)).sub continuous_const
  refine ⟨B, fun ω f => ?_, fun ω => ?_, fun t ht f => ?_⟩
  · have hh := (innerSL ℝ (regularizedTest f)).continuous.comp (hS ω)
    simpa only [B, Function.comp_def, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, real_inner_comm (regularizedTest f)] using hh
  · ext f
    simp [B, S, c, compactNoiseTime, show (fun _ : Fin 1 => (0 : ℝ)) = 0 from rfl]
  · have htest := ou_continuum_time_test_memLp t f
    have hK : (1 + t) • bridgeNoiseOperator (compactNoiseTime t) (regularizedTest f) =
        htest.toLp (timeTestFn t f) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (1 + t) (bridgeNoiseOperator (compactNoiseTime t) (regularizedTest f)),
        bridgeNoiseOperator_ae (compactNoiseTime t) (regularizedTest f), htest.coeFn_toLp] with p h₁ h₂ h₃
      rw [h₁, Pi.smul_apply, h₂, h₃, smul_eq_mul, ← mul_assoc, bridgeTimeTest_rescale ht,
        reconstructEval_regularizedTest, timeTestFn]
    have hzero : (fun ω => ⟪regularizedTest f, Y 0 ω⟫_ℝ) =ᵐ[P] 0 := by
      filter_upwards [hYae 0 (show (0 : Fin 1 → ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩),
        bridgeRandom_project A b 0 (regularizedTest f), Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)]
        with ω h₁ h₂ h₃
      rw [h₁]
      change ⟪regularizedTest f, bridgeRandom A b 0 ω⟫_ℝ = _
      rw [h₂, bridgeNoiseOperator_zero, map_zero, h₃]
    have hp := bridgeRandom_project A b (compactNoiseTime t) (regularizedTest f)
    have hscaled : A (htest.toLp (timeTestFn t f)) =
        (1 + t) • A (bridgeNoiseOperator (compactNoiseTime t) (regularizedTest f)) := by rw [← hK, map_smul]
    rw [noiseFromIsonormal_eval A htest, hscaled]
    filter_upwards [hYae (fun _ => c t) (hcy t), hzero, hp,
      Lp.coeFn_smul (1 + t) (A (bridgeNoiseOperator (compactNoiseTime t) (regularizedTest f)))]
      with ω h₁ h₂ hp₁ h₃
    have hYt : Y (fun _ : Fin 1 => compactNoiseTime t) ω =
        bridgeRandom A b (compactNoiseTime t) ω := by
      simpa only [c, max_eq_right ht, X] using h₁
    change ⟪S t ω, regularizedTest f⟫_ℝ = _
    rw [real_inner_comm (regularizedTest f) (S t ω)]
    dsimp only [S, c]
    rw [max_eq_right ht, inner_sub_right, inner_smul_right, hYt, hp₁, h₂, Pi.zero_apply, sub_zero, h₃,
      Pi.smul_apply, smul_eq_mul]


end Phi44.Proofs.Linear
