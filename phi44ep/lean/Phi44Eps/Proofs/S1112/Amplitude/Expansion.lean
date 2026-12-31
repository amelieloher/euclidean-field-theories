module

public import Phi44Eps.Proofs.S1112.Amplitude.Setting
public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.Amplitude.Continuity
import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Phi44Eps.Proofs.S1112.Amplitude.Limits
import Phi44Eps.Proofs.S1112.Amplitude.Lines
import Phi44Eps.Proofs.S1112.Amplitude.Main
import Phi44Eps.Proofs.S1112.Amplitude.Test
import Phi44Eps.Proofs.S1112.Calculus.ThreeLineIntegral
import Phi44Eps.Proofs.S1112.CovarianceFlow.Limit
import Phi44Eps.Proofs.S1112.CovarianceFlow.Weak
import Phi44Eps.Proofs.S1112.Free.Flow
import Phi44Eps.Proofs.S1112.Free.Fourier
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S1112.Shifted.Density

/-!
# The amplitude to second order

Paper `paper/phi44eps.tex`, the proof of e.thm.D (lines 4587–4618): Lemma 12.5 is integrated against one test function, first `ε ↓ 0` and then `r → ∞`, with the bound e.ampl.tail of the tail uniform in `ε`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs

namespace SmallEps

open CovFlow

variable {C r : ℝ} {ψ h : Space → ℝ}

/-! ### The limit of a large cutoff -/

private theorem riesz_cube {x : Space} (hx : x ≠ 0) (a : ℝ) : rieszKernel 0 x ^ 3 * (a - 1) = -((1 - a) / (2 * Real.pi * ‖x‖) ^ (9 / 2 : ℝ)) := by
  have h1 : 0 < 2 * Real.pi * ‖x‖ := by have := norm_pos_iff.2 hx; positivity
  have h2 : ((2 * Real.pi * ‖x‖) ^ (-(3 / 2) : ℝ)) ^ 3 = ((2 * Real.pi * ‖x‖) ^ (9 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le, ← Real.rpow_neg h1.le]
    norm_num
  rw [rieszKernel_zero, h2]
  ring

private theorem norm_cube_le (hr : 0 < r) (q : Space) {x : Space} (hx : x ≠ 0) :
    ‖freeCutDensity 0 r x ^ 3 * (Real.cos ⟪q, x⟫ - 1)‖ ≤ (1 - Real.cos ⟪q, x⟫) / (2 * Real.pi * ‖x‖) ^ (9 / 2 : ℝ) := by
  have h1 : 0 ≤ 1 - Real.cos ⟪q, x⟫ := sub_nonneg.2 (Real.cos_le_one _)
  have h2 := FreeField.freeCutDensity_nonneg le_rfl zero_lt_one hr hx
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h2 3), norm_sub_rev, Real.norm_of_nonneg h1]
  exact cube_le hr hx q

theorem abs_threeLines_le (hr : 0 < r) (q : Space) : |threeLines 0 r q| ≤ ‖q‖ ^ (3 / 2 : ℝ) / (15 * Real.pi ^ 3) := by
  obtain ⟨h1, h2⟩ := threeLineIntegral q
  rw [← h2, threeLines, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le h1 (FreeField.ae_ne_zero.mono fun x hx => norm_cube_le hr q hx)

theorem tendsto_threeLines (q : Space) : Tendsto (fun r => threeLines 0 r q) atTop (𝓝 (-(‖q‖ ^ (3 / 2 : ℝ) / (15 * Real.pi ^ 3)))) := by
  obtain ⟨h1, h2⟩ := threeLineIntegral q
  rw [← h2, ← integral_neg]
  unfold threeLines
  refine tendsto_integral_filter_of_dominated_convergence (fun x : Space => (1 - Real.cos ⟪q, x⟫) / (2 * Real.pi * ‖x‖) ^ (9 / 2 : ℝ)) ?_ ?_ h1 ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact ((FreeField.integrable_freeCutDensity le_rfl zero_lt_one hr).aestronglyMeasurable.pow 3).mul (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact FreeField.ae_ne_zero.mono fun x hx => norm_cube_le hr q hx
  · filter_upwards [FreeField.ae_ne_zero] with x hx
    rw [← riesz_cube hx]
    exact ((FreeField.tendsto_freeCutDensity_atTop le_rfl zero_lt_one hx).pow 3).mul_const _

/-- The number `∫ψ𝒢` at `ε = 0`. -/
@[expose] noncomputable def testMass (ψ : Space → ℝ) (ε : ℝ) : ℝ := ∫ x : Space, ψ x * rieszKernel ε x

/-- The limit of `g_*⁻² ∫ψ d𝒟_r`. -/
@[expose] noncomputable def testLimit (h : Space → ℝ) (r : ℝ) : ℝ := ∫ ξ : Space, h ξ * (6 * freeCutFourier 0 r ((2 * Real.pi) • ξ) ^ 2 * threeLines 0 r ((2 * Real.pi) • ξ))

private theorem momentum_ne {ξ : Space} (hξ : ξ ≠ 0) : (2 * Real.pi) • ξ ≠ 0 := smul_ne_zero (by have := Real.pi_pos; positivity) hξ

private theorem integrable_line_weight (T : TestPair ψ h) : Integrable fun ξ : Space => h ξ * ‖(2 * Real.pi) • ξ‖ ^ (-(3 / 2) : ℝ) := by
  refine ((T.integrable_mul_rpow (a := 3 / 2) (by norm_num) (by norm_num)).const_mul ((2 * Real.pi) ^ (-(3 / 2) : ℝ))).congr (.of_forall fun ξ => ?_)
  have hp := Real.pi_pos
  beta_reduce
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _)]
  ring

private theorem line_le (hr : 0 < r) {q : Space} (hq : q ≠ 0) : freeCutFourier 0 r q ≤ ‖q‖ ^ (-(3 / 2) : ℝ) := by
  have h1 := FreeField.freeCutFourier_le_rpow le_rfl zero_lt_one hr hq
  rwa [alphaExp_zero, ← Real.rpow_neg (norm_nonneg q)] at h1

private theorem tendsto_line {q : Space} (hq : q ≠ 0) : Tendsto (fun r => freeCutFourier 0 r q) atTop (𝓝 (‖q‖ ^ (-(3 / 2) : ℝ))) := by
  have h1 := FreeField.tendsto_freeCutFourier le_rfl zero_lt_one hq
  rwa [alphaExp_zero, ← Real.rpow_neg (norm_nonneg q)] at h1

private theorem measurable_line (hr : 0 < r) : AEStronglyMeasurable (fun ξ : Space => freeCutFourier 0 r ((2 * Real.pi) • ξ)) volume :=
  (FreeField.aestronglyMeasurable_freeCutFourier le_rfl zero_lt_one hr).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume (r := 2 * Real.pi) (by have := Real.pi_pos; positivity))

/-- The integral of the test function against `𝒢`, in momentum space. -/
private theorem testMass_eq (T : TestPair ψ h) : testMass ψ 0 = ∫ ξ : Space, h ξ * ‖(2 * Real.pi) • ξ‖ ^ (-(3 / 2) : ℝ) := by
  have hi : Integrable fun x : Space => ψ x * rieszKernel 0 x := by
    refine ((integrable_mul_rpow (a := 3 / 2) (by norm_num) T.isCc).const_mul ((2 * Real.pi) ^ (-(3 / 2) : ℝ))).congr (.of_forall fun x => ?_)
    have hp := Real.pi_pos
    beta_reduce
    rw [rieszKernel_zero, Real.mul_rpow (by positivity) (norm_nonneg _)]
    ring
  refine tendsto_nhds_unique (tendsto_free le_rfl zero_lt_one T.isCc hi) ?_
  have h1 : Tendsto (fun r => ∫ ξ : Space, h ξ * freeCutFourier 0 r ((2 * Real.pi) • ξ)) atTop (𝓝 (∫ ξ : Space, h ξ * ‖(2 * Real.pi) • ξ‖ ^ (-(3 / 2) : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ : Space => ‖h ξ * ‖(2 * Real.pi) • ξ‖ ^ (-(3 / 2) : ℝ)‖) ?_ ?_ (integrable_line_weight T).norm ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact T.continuous.aestronglyMeasurable.mul (measurable_line hr)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      refine FreeField.ae_ne_zero.mono fun ξ hξ => ?_
      have h2 := FreeField.freeCutFourier_pos le_rfl zero_lt_one hr ((2 * Real.pi) • ξ)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h2.le, Real.norm_of_nonneg (by positivity : 0 ≤ ‖(2 * Real.pi) • ξ‖ ^ (-(3 / 2) : ℝ))]
      exact mul_le_mul_of_nonneg_left (line_le hr (momentum_ne hξ)) (norm_nonneg _)
    · exact FreeField.ae_ne_zero.mono fun ξ hξ => (tendsto_line (momentum_ne hξ)).const_mul _
  refine h1.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  have hfin := FreeField.isFiniteMeasure_freeCutCov le_rfl zero_lt_one hr
  obtain ⟨M, -, hM⟩ := isCc_bounded T.isCc
  have h2 := T.vintegral (signedDiff (freeCutCov 0 r) 0)
  rw [KernelNorm.integral_signedDiff _ _ (.of_bound T.isCc.1.aestronglyMeasurable M (.of_forall hM)) (integrable_zero_measure), integral_zero_measure, sub_zero] at h2
  beta_reduce
  rw [h2]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  beta_reduce
  rw [fourier_signedDiff, measureFourier, FreeField.integral_freeCutCov le_rfl zero_lt_one hr, FreeField.integral_freeCutDensity_cos le_rfl zero_lt_one hr]
  simp [measureFourier]

/-- The limit of a large cutoff. -/
private theorem tendsto_testLimit (T : TestPair ψ h) : Tendsto (testLimit h) atTop (𝓝 (-(2 / (5 * Real.pi ^ 3)) * testMass ψ 0)) := by
  have hp := Real.pi_pos
  rw [testMass_eq T, ← integral_const_mul]
  unfold testLimit
  have key {q : Space} (hq : q ≠ 0) : (‖q‖ ^ (-(3 / 2) : ℝ)) ^ 2 * ‖q‖ ^ (3 / 2 : ℝ) = ‖q‖ ^ (-(3 / 2) : ℝ) := by
    rw [sq, mul_assoc, ← Real.rpow_add (norm_pos_iff.2 hq)]
    norm_num
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ : Space => 2 / (5 * Real.pi ^ 3) * ‖h ξ * ‖(2 * Real.pi) • ξ‖ ^ (-(3 / 2) : ℝ)‖) ?_ ?_ ((integrable_line_weight T).norm.const_mul _) ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h3 : AEStronglyMeasurable (fun ξ : Space => threeLines 0 r ((2 * Real.pi) • ξ)) volume := by
      have h4 : StronglyMeasurable fun ξ : Space => threeLines 0 r ((2 * Real.pi) • ξ) := by
        have h5 : AEStronglyMeasurable (fun x : Space => freeCutDensity 0 r x ^ 3) volume := (FreeField.integrable_freeCutDensity le_rfl zero_lt_one hr).aestronglyMeasurable.pow 3
        have h6 (q : Space) : threeLines 0 r q = ∫ x : Space, h5.mk _ x * (Real.cos ⟪q, x⟫ - 1) := integral_congr_ae (h5.ae_eq_mk.mono fun x hx => by beta_reduce; rw [← hx])
        simp only [h6]
        exact StronglyMeasurable.integral_prod_right (f := fun ξ x : Space => h5.mk _ x * (Real.cos ⟪(2 * Real.pi) • ξ, x⟫ - 1))
          ((h5.stronglyMeasurable_mk.comp_measurable measurable_snd).mul (Continuous.stronglyMeasurable (by fun_prop)))
      exact h4.aestronglyMeasurable
    exact T.continuous.aestronglyMeasurable.mul ((((measurable_line hr).pow 2).const_mul 6).mul h3)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    refine FreeField.ae_ne_zero.mono fun ξ hξ => ?_
    have hq := momentum_ne hξ
    have h2 := FreeField.freeCutFourier_pos le_rfl zero_lt_one hr ((2 * Real.pi) • ξ)
    have h3 := line_le hr hq
    have h4 := abs_threeLines_le hr ((2 * Real.pi) • ξ)
    have h5 := key hq
    generalize (2 * Real.pi) • ξ = q at *
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 6 * freeCutFourier 0 r q ^ 2), Real.norm_eq_abs (threeLines 0 r q), norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖q‖ ^ (-(3 / 2) : ℝ))]
    calc ‖h ξ‖ * (6 * freeCutFourier 0 r q ^ 2 * |threeLines 0 r q|) ≤ ‖h ξ‖ * (6 * (‖q‖ ^ (-(3 / 2) : ℝ)) ^ 2 * (‖q‖ ^ (3 / 2 : ℝ) / (15 * Real.pi ^ 3))) := by gcongr
      _ = 6 / (15 * Real.pi ^ 3) * (‖h ξ‖ * ((‖q‖ ^ (-(3 / 2) : ℝ)) ^ 2 * ‖q‖ ^ (3 / 2 : ℝ))) := by ring
      _ = 2 / (5 * Real.pi ^ 3) * (‖h ξ‖ * ‖q‖ ^ (-(3 / 2) : ℝ)) := by
        rw [h5]
        field_simp
        ring
  · refine FreeField.ae_ne_zero.mono fun ξ hξ => ?_
    have hq := momentum_ne hξ
    have h5 := key hq
    refine limit_eq ((((tendsto_line hq).pow 2).const_mul 6).mul (tendsto_threeLines _) |>.const_mul (h ξ)) ?_
    generalize (2 * Real.pi) • ξ = q at *
    calc h ξ * (6 * (‖q‖ ^ (-(3 / 2) : ℝ)) ^ 2 * -(‖q‖ ^ (3 / 2 : ℝ) / (15 * Real.pi ^ 3))) = -(6 / (15 * Real.pi ^ 3)) * (h ξ * ((‖q‖ ^ (-(3 / 2) : ℝ)) ^ 2 * ‖q‖ ^ (3 / 2 : ℝ))) := by ring
      _ = _ := by
        rw [h5]
        field_simp
        ring

/-! ### The limit of small `ε` -/

private theorem tendsto_testMass (hψ : IsCc ψ) : Tendsto (testMass ψ) (𝓝[>] 0) (𝓝 (testMass ψ 0)) := by
  unfold testMass
  have h1 := (integrable_mul_rpow (a := 3 / 2) (by norm_num) hψ).norm.add (integrable_mul_rpow (a := 1) (by norm_num) hψ).norm
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun ε => hψ.1.aestronglyMeasurable.mul (Shifted.measurable_rieszKernel ε).aestronglyMeasurable) ?_ (h1.const_mul (Real.Gamma (1 / 2))) ?_
  · filter_upwards [eventually_range (show (0 : ℝ) < 1 / 5 by norm_num)] with ε hε
    filter_upwards [FreeField.ae_ne_zero] with x hx
    have h2 := rieszKernel_le hε.1.le hε.2.le hx
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num] at h2
    rw [Pi.add_apply, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (-(3 / 2) : ℝ)), Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ (-1 : ℝ))]
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring)
  · exact FreeField.ae_ne_zero.mono fun x hx => (tendsto_rieszKernel hx).const_mul _

private theorem testMass_pos (T : TestPair ψ h) : 0 < testMass ψ 0 := by
  have hp := Real.pi_pos
  have hi : Integrable fun x : Space => ψ x * rieszKernel 0 x := by
    refine ((integrable_mul_rpow (a := 3 / 2) (by norm_num) T.isCc).const_mul ((2 * Real.pi) ^ (-(3 / 2) : ℝ))).congr (.of_forall fun x => ?_)
    beta_reduce
    rw [rieszKernel_zero, Real.mul_rpow (by positivity) (norm_nonneg _)]
    ring
  refine (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (T.nonneg x) (by rw [rieszKernel_zero]; positivity)) hi).2 ?_
  have h1 : 0 < volume (Metric.ball (0 : Space) 1 \ {0}) := by
    rw [measure_sdiff_null (measure_singleton _)]
    exact Metric.measure_ball_pos _ _ one_pos
  refine h1.trans_le (measure_mono fun x hx => ?_)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
  rw [Function.mem_support, rieszKernel_zero]
  exact (mul_pos (T.pos x (mem_ball_zero_iff.1 hx.1)) (by positivity)).ne'

/-- Lemma 12.5 against the test function. -/
private theorem tendsto_test (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (T : TestPair ψ h) (hr : 0 < r) :
    Tendsto (fun ε => (∫ᵛ x, ψ x ∂•covDefect ε r) / fixedCoupling ε ^ 2) (𝓝[>] 0) (𝓝 (testLimit h r)) := by
  have hR : Tendsto (fun ε => r ^ (alphaExp ε + 2)) (𝓝[>] 0) (𝓝 (r ^ (alphaExp 0 + 2))) := tendsto_rpow hr (a := fun ε => alphaExp ε + 2) (by have := continuous_alphaExp; fun_prop)
  have h1 : Tendsto (fun ε => ∫ ξ : Space, h ξ * (signedFourier (covDefect ε r) ((2 * Real.pi) • ξ) / fixedCoupling ε ^ 2)) (𝓝[>] 0) (𝓝 (testLimit h r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ : Space => C * (r ^ (alphaExp 0 + 2) + 1) * (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * |h ξ|)) (.of_forall fun ε => ?_) ?_ (T.moment.const_mul _)
      (.of_forall fun ξ => (tendsto_defect hS hr _).const_mul _)
    · exact (T.continuous.mul (((continuous_signedFourier _).comp (continuous_const_smul _)).div_const _)).aestronglyMeasurable
    · filter_upwards [hS, hR.eventually_le_const (lt_add_one _)] with ε H h2
      refine .of_forall fun ξ => ?_
      have hp := Real.pi_pos
      have hg := H.coupling_pos
      have hC : 0 < C := one_pos.trans_le H.one_le
      have h3 : |signedFourier (covDefect ε r) ((2 * Real.pi) • ξ) / fixedCoupling ε ^ 2| ≤ C * (r ^ (alphaExp 0 + 2) + 1) * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
        rw [abs_div, abs_of_pos (pow_pos hg 2), div_le_iff₀ (pow_pos hg 2)]
        refine (H.defect r hr _).trans ?_
        have h4 : ε ^ 2 ≤ fixedCoupling ε ^ 2 := pow_le_pow_left₀ H.pos.le H.coupling_bounds.1 2
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        calc C * ε ^ 2 * r ^ (alphaExp ε + 2) * (2 * Real.pi * ‖ξ‖) ^ 2 ≤ C * fixedCoupling ε ^ 2 * (r ^ (alphaExp 0 + 2) + 1) * (2 * Real.pi * ‖ξ‖) ^ 2 := by gcongr
          _ = _ := by ring
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans_eq (by ring)
  refine h1.congr fun ε => ?_
  rw [T.vintegral]
  simp only [← mul_div_assoc, integral_div]

/-- The amplitude at the order `g_*²`. -/
private theorem tendsto_amplitude (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hT : Phi44Eps.SecondOrderBounds.partTail.Stmt) :
    Tendsto (fun ε => (amplitude ε - 1) / fixedCoupling ε ^ 2) (𝓝[>] 0) (𝓝 (-(2 / (5 * Real.pi ^ 3)))) := by
  obtain ⟨ψ, h, T⟩ := exists_testPair
  obtain ⟨B, ε₀, hε₀, hB⟩ := hT
  obtain ⟨M, hM0, hM⟩ := isCc_bounded T.isCc
  obtain ⟨R, hR0, hR⟩ := T.isCc.2.isCompact.isBounded.exists_pos_norm_le
  set a : ℝ := max M R
  have ha1 (x : Space) (hx : a < ‖x‖) : ψ x = 0 := by
    by_contra h0
    exact absurd (hR x (subset_tsupport _ h0)) (not_le.2 ((le_max_right M R).trans_lt hx))
  have ha2 (x : Space) : |ψ x| ≤ a := (hM x).trans (le_max_left _ _)
  have hK := testMass_pos T
  have hp : Tendsto (fun ε => (amplitude ε - 1) / fixedCoupling ε ^ 2 * testMass ψ ε) (𝓝[>] 0) (𝓝 (-(2 / (5 * Real.pi ^ 3)) * testMass ψ 0)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have t1 : Tendsto (fun r : ℝ => |B a| * r ^ (-(2 / 5) : ℝ)) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop (y := 2 / 5) (by norm_num)).const_mul |B a|
    obtain ⟨r, hr1, hr2, hr3⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((t1.eventually_lt_const (show 0 < δ / 3 by positivity)).and
      ((Metric.tendsto_nhds.1 (tendsto_testLimit T)) (δ / 3) (by positivity)))).exists
    have hr : 0 < r := one_pos.trans_le hr1
    filter_upwards [hS, eventually_range hε₀, (Metric.tendsto_nhds.1 (tendsto_test hS T hr)) (δ / 3) (by positivity)] with ε H hε h4
    have hg := H.coupling_pos
    have h5 : |(amplitude ε - 1) / fixedCoupling ε ^ 2 * testMass ψ ε - (∫ᵛ x, ψ x ∂•covDefect ε r) / fixedCoupling ε ^ 2| ≤ |B a| * r ^ (-(2 / 5) : ℝ) := by
      have e : (amplitude ε - 1) / fixedCoupling ε ^ 2 * testMass ψ ε - (∫ᵛ x, ψ x ∂•covDefect ε r) / fixedCoupling ε ^ 2 =
          ((amplitude ε - 1) * (∫ x, ψ x * rieszKernel ε x) - ∫ᵛ x, ψ x ∂•covDefect ε r) / fixedCoupling ε ^ 2 := by
        rw [testMass]
        ring
      rw [e, abs_div, abs_of_pos (pow_pos hg 2), div_le_iff₀ (pow_pos hg 2)]
      refine (hB ε hε.1 hε.2 r hr1 a ψ T.isCc ha1 ha2).trans ?_
      have h6 : ε ^ 2 ≤ fixedCoupling ε ^ 2 := pow_le_pow_left₀ H.pos.le H.coupling_bounds.1 2
      have h7 : r ^ (alphaExp ε - 2) ≤ r ^ (-(2 / 5) : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [H.alpha.2])
      calc B a * ε ^ 2 * r ^ (alphaExp ε - 2) ≤ |B a| * fixedCoupling ε ^ 2 * r ^ (-(2 / 5) : ℝ) := by
            gcongr
            exact le_abs_self _
        _ = _ := by ring
    rw [Real.dist_eq] at h4 hr3 ⊢
    have h8 := abs_lt.1 h4
    have h9 := abs_lt.1 hr3
    have h10 := abs_le.1 h5
    rw [abs_lt]
    constructor <;> linarith
  have h1 := hp.div (tendsto_testMass T.isCc) hK.ne'
  rw [mul_div_cancel_right₀ _ hK.ne'] at h1
  refine h1.congr' (((tendsto_testMass T.isCc).eventually_ne hK.ne').mono fun ε h2 => ?_)
  rw [Pi.div_apply, mul_div_cancel_right₀ _ h2]

theorem tendsto_expansion (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hT : Phi44Eps.SecondOrderBounds.partTail.Stmt) :
    Tendsto (fun ε => (amplitude ε - 1) / ε ^ 2) (𝓝[>] 0) (𝓝 (-(8 * Real.pi / 405))) := by
  have h1 := (tendsto_amplitude hS hT).mul ((tendsto_coupling_div hS).pow 2)
  refine limit_eq (h1.congr' (hS.mono fun ε H => ?_)) ?_
  · have hg := H.coupling_pos.ne'
    have h0 := H.pos.ne'
    field_simp
  · rw [neg_mul, threeLine_constant]

end SmallEps

/-- **The amplitude to second order** (e.thm.D), from the statements on which its proof rests. -/
theorem amplitudeExpansion_of (h1 : Phi44Eps.SecondOrderBounds.partFourier.Stmt) (h2 : Phi44Eps.SecondOrderBounds.partTail.Stmt) (h3 : Phi44Eps.VertexForcingBound.Stmt)
    (h4 : Phi44Eps.CovarianceForcingBound.Stmt) (h5 : Phi44Eps.CovarianceDefectFormula.Stmt) (h6 : Phi44Eps.FixedShapeLeading.Stmt) (_h7 : Phi44Eps.LimitCovariance.Stmt)
    (h8 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h9 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h10 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt)
    (h11 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) (_h12 : Phi44Eps.CutoffFixedPointData.partDensity.Stmt) (h13 : Phi44Eps.ShiftedCovariance.partMass.Stmt)
    (_h14 : Phi44Eps.ShiftedCovariance.partClose.Stmt) : Phi44Eps.AmplitudeExpansion.Stmt := by
  obtain ⟨C, hS⟩ := SmallEps.exists_small h1 h3 h4 h5 h6 h8 h9 h10 h11 h13
  exact SmallEps.tendsto_expansion hS h2

end Phi44Eps.Proofs
