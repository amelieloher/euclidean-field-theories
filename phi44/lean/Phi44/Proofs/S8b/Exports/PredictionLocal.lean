module

public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Proofs.S8b.Exports.GradientNorm
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S8b.Exports.PredictionSplit
import Phi44.Proofs.S8b.Exports.PredictionResidual
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.ScoreIntegrability
import Phi44.Proofs.S8b.Exports.EnvelopeIntegral

/-! Estimates for the prediction on a single level, paper lines
2672–2677 and 2690. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal ContDiff

/-- Site moments give a uniform norm bound for the exponential in the
derivative estimate. -/
public theorem exports_prediction_site_exp {V : Type} {μ : Measure (V → ℝ)}
    [IsProbabilityMeasure μ] {x : V} {C : ℝ} (hC : 0 < C)
    (h : ∀ s : ℝ, 2 ≤ s →
      (∫⁻ φ, ‖φ x‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (C * Real.sqrt s)) :
    MemLp (fun φ => Real.exp (3 * |φ x|)) 2 μ ∧
      lpNorm (fun φ => Real.exp (3 * |φ x|)) 2 μ ≤
        (2 * Real.exp (6 ^ 2 / (4 * C ^ 2 * Real.exp 1)⁻¹)) ^ (1 / 2 : ℝ) := by
  obtain ⟨hl, _⟩ := exports_site_exp_memLp (measurable_pi_apply x) hC h 3
  have hh := (exports_site_exp_memLp (measurable_pi_apply x) hC h 6).2
  refine ⟨hl, ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hl.aestronglyMeasurable]
  have he (φ : V → ℝ) :
      ‖Real.exp (3 * |φ x|)‖ ^ (2 : ℝ) = Real.exp (6 * |φ x|) := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_two, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have he' : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [he', he]
  rw [← one_div (2 : ℝ)]
  exact Real.rpow_le_rpow (integral_nonneg (fun _ => Real.exp_nonneg _)) hh (by norm_num)

/-- A bound for the third derivative controls the orthogonal projection,
its gradient and the difference between the two coefficients. -/
public theorem exports_prediction_local
    {N : ℕ} [NeZero N] {H : TorusField N → ℝ} (hH : IsRegularEnergy H) (hμ : HasGibbsDensity H)
    {r K C Q R : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hC : 0 < C) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (j : TorusSite N) (F : TorusField N → ℂ) (hF : IsOddObservable j r 1 K F)
    (hMom : ∀ (x : TorusSite N) (s : ℝ), 2 ≤ s →
      (∫⁻ φ, ‖φ x‖ₑ ^ s ∂gibbsLaw H) ^ (1 / s) ≤ ENNReal.ofReal (C * Real.sqrt s))
    (hY : MemLp (wave j) 2 (gibbsLaw H))
    (hO : ∀ K' G, IsOddObservable j r 1 K' G →
      MemLp G 2 (gibbsLaw H) ∧ sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave j) G) ≤
        ENNReal.ofReal ((Q * K') ^ 2))
    (hG : (sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave j) (generator H (wave j)))).toReal ≤ R ^ 2) :
    let μ := gibbsLaw H
    let V := perpPart μ (wave j) F
    let cb := l2Inner μ (wave j) F / ((sqNorm μ (wave j)).toReal : ℂ)
    let E := (2 * Real.exp (6 ^ 2 / (4 * C ^ 2 * Real.exp 1)⁻¹)) ^ (1 / 2 : ℝ)
    let L := coerciveExpMass r ^ 4 * (3 * E)
    ∃ c : ℂ, ∃ U : TorusField N → ℂ,
      F = c • wave j + U ∧ fderiv ℝ U 0 = 0 ∧ IsOddObservable j r 1 K U ∧
      ‖c‖ ≤ ‖cb‖ + (L + R * Q) * K ∧
      MemLp F 2 μ ∧ ContDiff ℝ ∞ V ∧
      sqNorm μ V ≤ ENNReal.ofReal ((Q * K) ^ 2) ∧
      sqNormField μ (classicalGrad V) ≤ ENNReal.ofReal (((4 * L + 2 * R * Q) * K) ^ 2) ∧
      ∀ φ xs, ‖derivEntryC 3 V φ xs‖ ≤ K * ((N : ℝ) ^ 2)⁻¹ * envGrowth r 1 xs φ := by
  intro μ V cb E L
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨c, U, he, hU₀, hU, hthird⟩ := exports_split_odd_observable hF
  have hsite (x : TorusSite N) : MemLp (fun φ => φ x) 2 μ := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    · exact (hMom x 2 le_rfl).trans_lt ENNReal.ofReal_lt_top
    · exact (measurable_pi_apply x).aestronglyMeasurable
  have hS := (exports_regular_energy_integrability hH hsite).1
  obtain ⟨hUl, hUp⟩ := hO K U hU
  obtain ⟨hFl, hFp⟩ := hO K F hF
  obtain ⟨hc, hV, hGrad, hTd⟩ :=
    exports_level_residual_bounds hr hK (show 0 ≤ E by dsimp only [E]; positivity) hQ hR
      (hH.1.differentiable (by simp)) hμ j hU hU₀ hY hUl hS
      (fun x => exports_prediction_site_exp (μ := μ) hC (hMom x)) hG hUp
  let a := l2Inner μ (wave j) U / ((sqNorm μ (wave j)).toReal : ℂ)
  have hc' : ‖a‖ ≤ (L + R * Q) * K := hc
  have hp : l2Inner μ (wave j) (wave j) = ((sqNorm μ (wave j)).toReal : ℂ) := by
    rw [← exports_l2Inner_toLp hY hY, inner_self_eq_norm_sq_to_K, exports_sqNorm_eq_lpNorm_sq hY,
      ENNReal.toReal_ofReal (sq_nonneg _), Lp.norm_toLp, ← toReal_eLpNorm]
    push_cast
    rfl
  have hpos : (sqNorm μ (wave j)).toReal ≠ 0 := by
    have Hpos := exports_sqNorm_wave_pos hμ j
    exact (ENNReal.toReal_pos Hpos.ne' (by rw [exports_sqNorm_eq_lpNorm_sq hY]; exact ENNReal.ofReal_ne_top)).ne'
  have ha : cb = c + a := by
    unfold cb a
    have h := (exports_l2Inner_toLp hY hFl).symm
    change l2Inner μ (wave j) F = _ at h
    have hy : hFl.toLp F = c • hY.toLp (wave j) + hUl.toLp U := by
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun he))
    rw [hy, inner_add_right, inner_smul_right, exports_l2Inner_toLp hY hY,
      exports_l2Inner_toLp hY hUl, hp] at h
    rw [h, add_div, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos)]
  have heV : V = perpPart μ (wave j) U := by
    change F - cb • wave j = U - a • wave j
    rw [he, ha, add_smul]
    abel
  refine ⟨c, U, he, hU₀, hU, ?_, hFl, heV.symm ▸ hV, hFp, heV.symm ▸ hGrad, ?_⟩
  · rw [show c = cb - a by rw [ha, add_sub_cancel_right]]
    exact (norm_sub_le _ _).trans (add_le_add_right hc' _)
  · intro φ xs
    rw [heV, hTd, hthird]
    simpa only [one_smul] using hF.2.2.2 φ xs

end Phi44.Proofs
