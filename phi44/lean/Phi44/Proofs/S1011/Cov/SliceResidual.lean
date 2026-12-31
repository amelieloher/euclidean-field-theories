module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The second difference of the Poisson resolvent. The disc variable is
rescaled to radius one from the disc in paper lines 3192–3205. -/

namespace Phi44.Proofs

open MeasureTheory Filter Complex
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- The normalized resolvent of a finite positive measure. -/
@[expose] public noncomputable def covariance_sliceResolvent
    (μ : Measure α) (h : α → ℝ) (z : ℂ) : ℂ :=
  ∫ w, (1 + z * (h w : ℂ))⁻¹ ∂μ

/-- The residual after comparison with the reciprocal of the affine dispersion. -/
@[expose] public noncomputable def covariance_sliceResidual
    (μ : Measure α) (h : α → ℝ) (a b : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) + (b : ℂ) * z) ^ 2 * covariance_sliceResolvent μ h z - ((a : ℂ) + (b : ℂ) * z)

private theorem denominator_norm {z : ℂ} (hz : ‖z‖ ≤ 2) {u : ℝ} (hu : |u| ≤ 1 / 20) :
    (9 / 10 : ℝ) ≤ ‖1 + z * (u : ℂ)‖ := by
  have hh := norm_sub_le (1 + z * (u : ℂ)) (z * (u : ℂ))
  rw [add_sub_cancel_right, norm_one, norm_mul, norm_real, Real.norm_eq_abs] at hh
  have hm := mul_le_mul hz hu (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [hh, hm]

private theorem resolvent_measurable {h : α → ℝ} (hh : Measurable h) (z : ℂ) :
    Measurable (fun w => (1 + z * (h w : ℂ))⁻¹) :=
  (measurable_const.add (measurable_const.mul (continuous_ofReal.measurable.comp hh))).inv

private theorem resolvent_integrable (μ : Measure α) [IsFiniteMeasure μ] {h : α → ℝ}
    (hh : Measurable h) (hb : ∀ w, |h w| ≤ 1 / 20) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    Integrable (fun w => (1 + z * (h w : ℂ))⁻¹) μ := by
  refine Integrable.of_bound (resolvent_measurable hh z).aestronglyMeasurable 2
    (Eventually.of_forall fun w => ?_)
  rw [norm_inv, inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) (denominator_norm hz (hb w)))]
  linarith only [denominator_norm hz (hb w)]

private theorem integral_ofReal' (μ : Measure α) (f : α → ℝ) :
    (∫ w, (f w : ℂ) ∂μ) = ((∫ w, f w ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private theorem second_difference_identity {a b u : ℝ} (hu : |u| ≤ 1 / 20) :
    (↑a : ℂ) ^ 2 - 2 * (((a : ℂ) - (b : ℂ) / 2) ^ 2 * (1 - (u : ℂ) / 2)⁻¹) +
      ((a : ℂ) - (b : ℂ)) ^ 2 * (1 - (u : ℂ))⁻¹ =
      ((b - a * u) ^ 2 / (2 * ((1 - u / 2) * (1 - u))) : ℝ) := by
  have hu₀ : (1 - (u : ℝ)) ≠ 0 := by linarith only [(abs_le.mp hu).2]
  have hu₁ : (1 - (u : ℝ) / 2) ≠ 0 := by linarith only [(abs_le.mp hu).2]
  have h₀ : (1 - (u : ℂ)) ≠ 0 := by exact_mod_cast hu₀
  have h₁ : (1 - (u : ℂ) / 2) ≠ 0 := by exact_mod_cast hu₁
  have h₂ : (2 - (u : ℂ)) ≠ 0 := by
    intro he
    apply h₁
    linear_combination he / 2
  push_cast
  field_simp [h₀, h₁, h₂]
  ring

private theorem second_difference_positive {a b u : ℝ} (hu : |u| ≤ 1 / 20) :
    (b - a * u) ^ 2 / 4 ≤ (b - a * u) ^ 2 / (2 * ((1 - u / 2) * (1 - u))) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hu
  have hp : 0 < 2 * ((1 - u / 2) * (1 - u)) := by
    exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have hle : 2 * ((1 - u / 2) * (1 - u)) ≤ 4 := by
    have hmul := mul_le_mul (show 1 - u / 2 ≤ 41 / 40 by linarith)
      (show 1 - u ≤ 21 / 20 by linarith) (show 0 ≤ 1 - u by linarith) (by norm_num)
    linarith only [hmul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hp hle

private theorem affine_expansion {a b u : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) (hu : |u| ≤ 1 / 20) :
    ((a : ℂ) + (b : ℂ) * z) ^ 2 * (1 + z * (u : ℂ))⁻¹ =
    (a : ℂ) ^ 2 + z * (2 * (a : ℂ) * (b : ℂ) - (a : ℂ) ^ 2 * (u : ℂ)) +
      z ^ 2 * (((b - a * u) ^ 2 : ℝ) : ℂ) * (1 + z * (u : ℂ))⁻¹ := by
  have hh : 1 + z * (u : ℂ) ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 9 / 10).trans_le (denominator_norm (hz.trans (by norm_num)) hu))
  push_cast
  field_simp [hh]
  ring

private theorem square_integrable (μ : Measure α) [IsFiniteMeasure μ] {h : α → ℝ}
    (hh : Measurable h) (hb : ∀ w, |h w| ≤ 1 / 20) (a b : ℝ) :
    Integrable (fun w => (b - a * h w) ^ 2) μ := by
  refine Integrable.of_bound ((measurable_const.sub (measurable_const.mul hh)).pow_const 2).aestronglyMeasurable
    ((|b| + |a| / 20) ^ 2) ?_
  exact Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc
      _ ≤ |b| + |a * h w| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, show |a| / 20 = |a| * (1 / 20) by ring]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hb w) (abs_nonneg a)) _

private theorem resolvent_norm {u : ℝ} (hu : |u| ≤ 1 / 20) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 + z * (u : ℂ))⁻¹‖ ≤ 2 := by
  rw [norm_inv, inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) (denominator_norm (hz.trans (by norm_num)) hu))]
  linarith only [denominator_norm (hz.trans (by norm_num)) hu]

private theorem residual_integral (μ : Measure α) (h : α → ℝ) (a b : ℝ) (z : ℂ) :
    covariance_sliceResidual μ h a b z =
      (∫ w, ((a : ℂ) + (b : ℂ) * z) ^ 2 * (1 + z * (h w : ℂ))⁻¹ ∂μ) -
        ((a : ℂ) + (b : ℂ) * z) := by
  rw [covariance_sliceResidual, covariance_sliceResolvent, integral_const_mul]

/-- Three real values control the residual on the entire complex disc. The
positive second difference bounds the quadratic remainder in the expansion. -/
public theorem covariance_sliceResidual_norm_le (μ : Measure α) [IsFiniteMeasure μ]
    {h : α → ℝ} (hh : Measurable h) (hb : ∀ w, |h w| ≤ 1 / 20) {a b M : ℝ}
    (h0 : ‖covariance_sliceResidual μ h a b 0‖ ≤ M)
    (h1 : ‖covariance_sliceResidual μ h a b (-1 / 2)‖ ≤ M)
    (h2 : ‖covariance_sliceResidual μ h a b (-1)‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖covariance_sliceResidual μ h a b z‖ ≤ 101 * M := by
  let E := covariance_sliceResidual μ h a b
  let Q (w : α) := (b - a * h w) ^ 2
  let L (z : ℂ) (w : α) := ((a : ℂ) + (b : ℂ) * z) ^ 2 * (1 + z * (h w : ℂ))⁻¹
  let D (w : α) := Q w / (2 * ((1 - h w / 2) * (1 - h w)))
  let z₁ : ℂ := -1 / 2
  have hz₁ : ‖z₁‖ = 1 / 2 := by simp [z₁]
  have hz₁' : ‖z₁‖ ≤ 1 := hz₁.le.trans (by norm_num)
  have hQ : Integrable Q μ := square_integrable μ hh hb a b
  have hL (z : ℂ) (hz : ‖z‖ ≤ 1) : Integrable (L z) μ :=
    (resolvent_integrable μ hh hb (hz.trans (by norm_num))).const_mul _
  have hL0 := hL 0 (by simp only [norm_zero, zero_le_one])
  have hL1 := hL z₁ hz₁'
  have hL2 := hL (-1) (by simp only [norm_neg, norm_one, le_refl])
  have hD (w : α) : L 0 w - 2 * L z₁ w + L (-1) w = (D w : ℂ) := by
    change L 0 w - 2 * L z₁ w + L (-1) w =
      (( (b - a * h w) ^ 2 / (2 * ((1 - h w / 2) * (1 - h w))) : ℝ) : ℂ)
    convert second_difference_identity (a := a) (b := b) (hb w) using 1
    dsimp only [L, z₁]
    ring_nf
  have hDI : Integrable D μ := by
    have hi := (hL0.sub (hL1.const_mul 2)).add hL2
    have hi' : Integrable (fun w => (D w : ℂ)) μ := hi.congr (Eventually.of_forall hD)
    have hr : Integrable (fun w => ((D w : ℂ)).re) μ := hi'.re
    simpa only [ofReal_re] using hr
  have hdiff : E 0 - 2 * E z₁ + E (-1) = ((∫ w, D w ∂μ : ℝ) : ℂ) := by
    rw [← integral_ofReal' μ, integral_congr_ae (Eventually.of_forall fun w => (hD w).symm)]
    have hi : Integrable (fun w => L 0 w - 2 * L z₁ w) μ := hL0.sub (hL1.const_mul 2)
    rw [integral_add hi hL2, integral_sub hL0 (hL1.const_mul 2), integral_const_mul 2 (L z₁)]
    have he (z : ℂ) : E z = (∫ w, L z w ∂μ) - ((a : ℂ) + (b : ℂ) * z) :=
      residual_integral μ h a b z
    rw [he 0, he z₁, he (-1)]
    dsimp only [z₁]
    ring
  have hboundD : ‖E 0 - 2 * E z₁ + E (-1)‖ ≤ 4 * M := by
    calc
      _ ≤ ‖E 0‖ + ‖2 * E z₁‖ + ‖E (-1)‖ :=
        (norm_add_le ..).trans (add_le_add_left (norm_sub_le ..) _)
      _ ≤ M + 2 * M + M := by
        rw [norm_mul, norm_ofNat]
        exact add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 (by norm_num))) h2
      _ = _ := by ring
  have hDreal : (∫ w, D w ∂μ) ≤ 4 * M := by
    rw [hdiff, norm_real, Real.norm_eq_abs] at hboundD
    exact (le_abs_self _).trans hboundD
  have hQbound : (∫ w, Q w ∂μ) ≤ 16 * M := by
    have h := integral_mono (hQ.div_const 4) hDI (fun w => second_difference_positive (a := a) (b := b) (hb w))
    rw [integral_div] at h
    linarith only [h, hDreal]
  let R (z : ℂ) (w : α) := (Q w : ℂ) * (1 + z * (h w : ℂ))⁻¹
  have hR (z : ℂ) (hz : ‖z‖ ≤ 1) : Integrable (R z) μ := by
    have hQc : Integrable (fun w => (Q w : ℂ)) μ := hQ.ofReal
    simpa only [R, mul_comm] using hQc.bdd_mul (resolvent_measurable hh z).aestronglyMeasurable
      (Eventually.of_forall fun w => resolvent_norm (hb w) hz)
  let A (w : α) : ℂ := 2 * (a : ℂ) * (b : ℂ) - (a : ℂ) ^ 2 * (h w : ℂ)
  have hhI : Integrable h μ := Integrable.of_bound hh.aestronglyMeasurable (1 / 20)
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hb w)
  have hAI : Integrable A μ := by
    have hhc : Integrable (fun w => (h w : ℂ)) μ := hhI.ofReal
    exact (integrable_const _).sub (hhc.const_mul _)
  let B := (∫ w, A w ∂μ) - (b : ℂ)
  have hexp (z : ℂ) (hz : ‖z‖ ≤ 1) :
      E z = E 0 + z * B + z ^ 2 * (∫ w, R z w ∂μ) := by
    have hpoint (w : α) : L z w = (a : ℂ) ^ 2 + z * A w + z ^ 2 * R z w := by
      convert affine_expansion (a := a) (b := b) hz (hb w) using 1
      unfold R Q
      ring
    change covariance_sliceResidual μ h a b z = _
    rw [residual_integral]
    change (∫ w, L z w ∂μ) - _ = _
    simp_rw [hpoint]
    have hi : Integrable (fun w => (a : ℂ) ^ 2 + z * A w) μ :=
      (integrable_const _).add (hAI.const_mul _)
    rw [integral_add hi ((hR z hz).const_mul _),
      integral_add (integrable_const _) (hAI.const_mul _), integral_const_mul, integral_const_mul]
    have hE0 : E 0 = (∫ _ : α, (a : ℂ) ^ 2 ∂μ) - (a : ℂ) := by
      simp only [E, residual_integral, mul_zero, add_zero, zero_mul, inv_one, mul_one]
    rw [hE0]
    dsimp only [B]
    ring
  have hRbound (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖z ^ 2 * (∫ w, R z w ∂μ)‖ ≤ 32 * M := by
    have ht : ‖∫ w, R z w ∂μ‖ ≤ 32 * M := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc
        _ ≤ ∫ w, 2 * Q w ∂μ := by
          apply integral_mono (hR z hz).norm (hQ.const_mul 2)
          intro w
          change ‖(Q w : ℂ) * (1 + z * (h w : ℂ))⁻¹‖ ≤ 2 * Q w
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm 2]
          exact mul_le_mul_of_nonneg_left (resolvent_norm (hb w) hz) (sq_nonneg _)
        _ ≤ _ := by rw [integral_const_mul]; linarith only [hQbound]
    rw [norm_mul, norm_pow]
    have hzz : ‖z‖ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hz 2
    exact (mul_le_of_le_one_left (norm_nonneg _) hzz).trans ht
  have hb₁ : ‖B‖ ≤ 68 * M := by
    have heq : z₁ * B = (E z₁ - E 0) - z₁ ^ 2 * (∫ w, R z₁ w ∂μ) := by
      rw [hexp z₁ hz₁']
      ring
    have hest := (norm_sub_le (E z₁ - E 0) (z₁ ^ 2 * (∫ w, R z₁ w ∂μ))).trans
      (add_le_add (norm_sub_le (E z₁) (E 0)) (hRbound z₁ hz₁'))
    rw [← heq, norm_mul, hz₁] at hest
    linarith only [hest, h1, h0]
  change ‖E z‖ ≤ _
  rw [hexp z hz]
  calc
    _ ≤ ‖E 0‖ + ‖z * B‖ + ‖z ^ 2 * (∫ w, R z w ∂μ)‖ :=
      (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ M + 68 * M + 32 * M := by
      rw [norm_mul]
      exact add_le_add (add_le_add h0 ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hb₁)) (hRbound z hz)
    _ = _ := by ring

/-- Differentiation under the finite positive measure is justified on the
normalized open disc by a common derivative bound. -/
public theorem covariance_sliceResolvent_differentiableOn (μ : Measure α) [IsFiniteMeasure μ]
    {h : α → ℝ} (hh : Measurable h) (hb : ∀ w, |h w| ≤ 1 / 20) :
    DifferentiableOn ℂ (covariance_sliceResolvent μ h) (Metric.ball 0 2) := by
  intro z hz
  have hzn : ‖z‖ ≤ 2 := (by simpa only [Metric.mem_ball, dist_zero_right] using hz :
    ‖z‖ < 2).le
  let F (z : ℂ) (w : α) := (1 + z * (h w : ℂ))⁻¹
  let F' (z : ℂ) (w : α) := -(h w : ℂ) / (1 + z * (h w : ℂ)) ^ 2
  have hmeas (z : ℂ) : Measurable (F' z) := by
    have hc := continuous_ofReal.measurable.comp hh
    exact hc.neg.div ((measurable_const.add (measurable_const.mul hc)).pow_const _)
  have hdiff (w : α) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 2) :
      HasDerivAt (fun z => F z w) (F' z w) z := by
    have hzn : ‖z‖ ≤ 2 := (by simpa only [Metric.mem_ball, dist_zero_right] using hz :
      ‖z‖ < 2).le
    have hn : 1 + z * (h w : ℂ) ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 9 / 10).trans_le (denominator_norm hzn (hb w)))
    change HasDerivAt ((fun x : ℂ => 1 + x * (h w : ℂ))⁻¹) (F' z w) z
    simpa only [F', one_mul, id_eq] using (((hasDerivAt_id z).mul_const (h w : ℂ)).const_add 1).inv hn
  have hbd (w : α) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 2) : ‖F' z w‖ ≤ 1 := by
    have hzn : ‖z‖ ≤ 2 := (by simpa only [Metric.mem_ball, dist_zero_right] using hz :
      ‖z‖ < 2).le
    have hd := denominator_norm hzn (hb w)
    have hdp : 0 < ‖1 + z * (h w : ℂ)‖ := (by norm_num : (0 : ℝ) < 9 / 10).trans_le hd
    change ‖-(h w : ℂ) / (1 + z * (h w : ℂ)) ^ 2‖ ≤ _
    rw [norm_div, norm_neg, norm_real, Real.norm_eq_abs, norm_pow,
      div_le_iff₀ (sq_pos_of_pos hdp), one_mul]
    exact (hb w).trans ((by norm_num : (1 / 20 : ℝ) ≤ (9 / 10) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hd 2))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := fun _ => 1) (Metric.isOpen_ball.mem_nhds hz)
    (Eventually.of_forall fun z => (resolvent_measurable hh z).aestronglyMeasurable)
    (resolvent_integrable μ hh hb hzn) (hmeas z).aestronglyMeasurable
    (Eventually.of_forall hbd) (integrable_const _) (Eventually.of_forall hdiff)
  exact hd.2.differentiableAt.differentiableWithinAt

end Phi44.Proofs
