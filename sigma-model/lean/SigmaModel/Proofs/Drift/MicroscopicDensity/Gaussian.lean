module

public import SigmaModel.Proofs.Drift.MicroscopicDensity.Coordinates
public import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Gaussian integration in DriftMicroscopicDensity, L2513 and L2522–L2525 -/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal
open SigmaModel.Bg SigmaModel.GaussianCoordinates

namespace SigmaModel.DriftMicroDensity

noncomputable section

variable {s d : ℕ} [NeZero s]

@[expose] def chartGaussian (s d : ℕ) [NeZero s] (b : ℝ) : Measure (Free s d) :=
  gaussianCoords 0 (b • precision s d)⁻¹

@[expose] def chartMass (s d : ℕ) [NeZero s] (b : ℝ) : ℝ :=
  Real.sqrt ((b • precision s d)⁻¹).det *
    (2 * Real.pi) ^ ((Fintype.card (FreeSite s × Fin d) : ℝ) / 2)

private theorem scaled_posDef {b : ℝ} (hb : 0 < b) :
    (b • precision s d).PosDef :=
  precision_posDef.smul hb

theorem chartMass_pos {b : ℝ} (hb : 0 < b) : 0 < chartMass s d b := by
  rw [chartMass]
  exact mul_pos (Real.sqrt_pos.2 (scaled_posDef hb).inv.det_pos)
    (Real.rpow_pos_of_pos (by positivity) _)

theorem integral_chartGaussian {b : ℝ} (hb : 0 < b) (f : Free s d → ℝ) :
    (∫ z, f z * Real.exp (-b * quadratic z)) =
      chartMass s d b * ∫ z, f z ∂chartGaussian s d b := by
  let m := chartMass s d b
  have hm : 0 < m := chartMass_pos hb
  have hd := GaussianDensity.proof (0 : Free s d) (b • precision s d)⁻¹
    (scaled_posDef hb).inv
  have hS : ((b • precision s d)⁻¹)⁻¹ = b • precision s d :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (scaled_posDef hb).det_pos.ne')
  have hp (z : Free s d) :
      -(z ⬝ᵥ ((b • precision s d) *ᵥ z)) / 2 = -b * quadratic z := by
    rw [quadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  rw [chartGaussian, hd]
  simp only [sub_zero, hS, hp]
  change _ = m * ∫ z, f z ∂volume.withDensity
    (fun z => ENNReal.ofReal (m⁻¹ * Real.exp (-b * quadratic z)))
  rw [integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    change f z * Real.exp (-b * quadratic z) =
      m * (ENNReal.ofReal (m⁻¹ * Real.exp (-b * quadratic z))).toReal • f z
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hm.le) (Real.exp_pos _).le),
      smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul, mul_comm]
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_quadratic)).const_mul
      m⁻¹).measurable.ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem gauge_gaussian :
    (chartGaussian s d 1).map (gauge (s := s) (d := d)) = driftMicroscopicGaussian d s := by
  let M := componentwise d (gaugeMatrix s)
  let S := (precision s d)⁻¹
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) M).toContinuousLinearMap
  have hL : (fun z : EuclideanSpace ℝ (FreeSite s × Fin d) => gauge z.ofLp) =
      WithLp.ofLp ∘ L := rfl
  rw [chartGaussian, one_smul, driftMicroscopicGaussian, gaussianCoords,
    Measure.map_map continuous_gauge.measurable (by fun_prop), WithLp.toLp_zero]
  change (multivariateGaussian 0 S).map
    (fun z : EuclideanSpace ℝ (FreeSite s × Fin d) => gauge z.ofLp) = _
  rw [hL, ← Measure.map_map (by fun_prop) L.continuous.measurable]
  have h := GaussianAffineImage.proof (0 : EuclideanSpace ℝ (FreeSite s × Fin d))
    (0 : EuclideanSpace ℝ (Site s s × Fin d)) S M precision_posDef.inv.posSemidef
  dsimp only at h
  simp only [zero_add, map_zero] at h
  rw [h]
  have hcov : M * S * Mᵀ = driftMicroscopicCov d s := gauge_covariance
  rw [hcov, gaussianCoords, WithLp.toLp_zero]

theorem integral_gauge_gaussian (f : (Site s s × Fin d → ℝ) → ℝ) (hf : Measurable f) :
    (∫ z, f (gauge z) ∂chartGaussian s d 1) = ∫ z, f z ∂driftMicroscopicGaussian d s := by
  rw [← gauge_gaussian, integral_map continuous_gauge.measurable.aemeasurable
    hf.aestronglyMeasurable]

theorem chartGaussian_probability (b : ℝ) : IsProbabilityMeasure (chartGaussian s d b) := by
  rw [chartGaussian, gaussianCoords]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem integral_chart_half (f : Free s d → ℝ) :
    chartMass s d (1 / 2) *
        (∫ z, f z * Real.exp (-(quadratic z / 2)) ∂chartGaussian s d (1 / 2)) =
      chartMass s d 1 * (∫ z, f z ∂chartGaussian s d 1) := by
  have h := integral_chartGaussian (s := s) (d := d) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun z => f z * Real.exp (-(quadratic z / 2)))
  rw [← h, ← integral_chartGaussian one_pos]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change f z * Real.exp (-(quadratic z / 2)) * Real.exp (-(1 / 2) * quadratic z) =
    f z * Real.exp (-1 * quadratic z)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem normalized_norm {z : Free s d} (hz : z ≠ 0) :
    ‖‖z‖⁻¹ • z‖ = (1 : ℝ) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']

theorem quadratic_coercive : ∃ c : ℝ, 0 < c ∧ ∀ z : Free s d, c * ‖z‖ ^ 2 ≤ quadratic z := by
  let S := Metric.sphere (0 : Free s d) 1
  have hk : IsCompact S := isCompact_sphere _ _
  by_cases hs : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hk.exists_isMinOn hs continuous_quadratic.continuousOn
    have hzn : ‖z‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := by
      intro hz0
      simp [hz0] at hzn
    refine ⟨quadratic z, quadratic_pos hz0, fun u => ?_⟩
    by_cases hu : u = 0
    · simp [hu, quadratic]
    · have hm := hmin (show ‖u‖⁻¹ • u ∈ S by
        simpa only [S, Metric.mem_sphere, dist_zero_right] using normalized_norm hu)
      change quadratic z ≤ quadratic (‖u‖⁻¹ • u) at hm
      rwa [quadratic_smul, inv_pow, inv_mul_eq_div, le_div_iff₀
        (pow_pos (norm_pos_iff.mpr hu) _)] at hm
  · refine ⟨1, one_pos, fun z => ?_⟩
    have hz : z = 0 := by
      by_contra hz
      have hzS : ‖z‖⁻¹ • z ∈ S := by
        simpa only [S, Metric.mem_sphere, dist_zero_right] using normalized_norm hz
      exact hs ⟨_, hzS⟩
    simp [hz, quadratic]

theorem chart_finrank :
    (Module.finrank ℝ (Free s d) : ℝ) = d * ((s : ℝ) ^ 2 - 1) := by
  have hs : 1 ≤ s * s := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne s) (NeZero.ne s))
  simp only [Free, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    ne_eq, Fintype.card_subtype_compl, Nat.cast_mul]
  have h : Fintype.card {x : Site s s // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun x => Subtype.ext x.property⟩
  rw [h, ZMod.card, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_one, pow_two, mul_comm]

end

end SigmaModel.DriftMicroDensity
