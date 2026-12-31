module

public import SigmaModel.Statements.Bg.Sphere.ZonalSmoothing
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Zonal density for the smoothing at L3275–L3282. -/

public section

open MeasureTheory

namespace SigmaModel.Bg

namespace Zonal

noncomputable section

theorem norm_spinProj_sq {n : ℕ} (e : Sph n) (v : Amb n) :
    ‖spinProj (e : Amb n) v‖ ^ 2 = ‖v‖ ^ 2 - inner ℝ (e : Amb n) v ^ 2 := by
  rw [spinProj, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm v (e : Amb n)]
  have he : ‖(e : Amb n)‖ = 1 := by simp
  rw [he]
  ring

theorem chord_sq {n : ℕ} (e q : Sph n) :
    dist e q ^ 2 = 2 - 2 * inner ℝ (e : Amb n) (q : Amb n) := by
  change dist (e : Amb n) (q : Amb n) ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real]
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  rw [he, hq]
  ring

theorem continuous_profile {n : ℕ} (ε : ℝ) (e : Sph n) :
    Continuous (zonalProfile ε e) := by
  unfold zonalProfile spinProj
  exact ((Real.smoothTransition.continuous.comp (by fun_prop)).mul
    (by fun_prop)).mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp (by fun_prop))

private theorem profile_nonneg {n : ℕ} (ε : ℝ) (e q : Sph n) :
    0 ≤ zonalProfile ε e q := by
  unfold zonalProfile
  dsimp only
  by_cases h : 0 ≤ inner ℝ (e : Amb n) (q : Amb n)
  · exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) h) (expNegInvGlue.nonneg _)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith [lt_of_not_ge h]), zero_mul, zero_mul]

theorem profile_eq_zero_of_chord_sq {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {e q : Sph n} (hd : 2 * ε ^ 2 ≤ dist e q ^ 2) : zonalProfile ε e q = 0 := by
  let h := inner ℝ (e : Amb n) (q : Amb n)
  change Real.smoothTransition (4 * h - 2) * h *
    expNegInvGlue (1 - ‖spinProj (e : Amb n) (q : Amb n)‖ ^ 2 / ε ^ 2) = 0
  by_cases hh : h ≤ 1 / 2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · have hproj : ‖spinProj (e : Amb n) (q : Amb n)‖ ^ 2 = 1 - h ^ 2 := by
      rw [norm_spinProj_sq, show ‖(q : Amb n)‖ = 1 by simp, one_pow]
    rw [chord_sq] at hd
    change 2 * ε ^ 2 ≤ 2 - 2 * h at hd
    have h₁ : 0 ≤ 1 - h := by linarith [sq_nonneg ε]
    have h₂ : ε ^ 2 ≤ 1 - h ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ h by linarith [lt_of_not_ge hh]) h₁]
    rw [hproj, expNegInvGlue.zero_of_nonpos, mul_zero]
    exact sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa using h₂))

private theorem profile_symm {n : ℕ} (ε : ℝ) (e q : Sph n) :
    zonalProfile ε e q = zonalProfile ε q e := by
  unfold zonalProfile
  rw [norm_spinProj_sq, norm_spinProj_sq, show ‖(q : Amb n)‖ = 1 by simp,
    show ‖(e : Amb n)‖ = 1 by simp, real_inner_comm (q : Amb n) (e : Amb n)]

private theorem profile_rot {n : ℕ} (ε : ℝ) (e q : Sph n)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    zonalProfile ε (rotSpin g e) (rotSpin g q) = zonalProfile ε e q := by
  unfold zonalProfile
  rw [norm_spinProj_sq, norm_spinProj_sq]
  change Real.smoothTransition (4 * inner ℝ (g e) (g q) - 2) * inner ℝ (g e) (g q) *
    expNegInvGlue (1 - (‖g q‖ ^ 2 - inner ℝ (g e) (g q) ^ 2) / ε ^ 2) = _
  rw [g.inner_map_map, g.norm_map]

theorem normalizer_rot {n : ℕ} (ε : ℝ) (e : Sph n) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    (∫ q, zonalProfile ε (rotSpin g e) q ∂sphUnif n) =
      ∫ q, zonalProfile ε e q ∂sphUnif n := by
  have hm := SphereUniform.proof n g
  calc
    _ = ∫ q, zonalProfile ε (rotSpin g e) (rotSpin g q) ∂sphUnif n := by
      rw [← integral_map hm.measurable.aemeasurable
        (continuous_profile ε (rotSpin g e)).aestronglyMeasurable, hm.map_eq]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun q => profile_rot ε e q g)

theorem normalizer_eq {n : ℕ} (ε : ℝ) (e q : Sph n) :
    (∫ v, zonalProfile ε e v ∂sphUnif n) = ∫ v, zonalProfile ε q v ∂sphUnif n := by
  let g := (ℝ ∙ ((e : Amb n) - (q : Amb n)))ᗮ.reflection
  have hg : rotSpin g e = q := Subtype.ext (Submodule.reflection_sub (by simp))
  simpa only [hg] using (normalizer_rot ε e g).symm

private theorem finite_sph (n : ℕ) : IsFiniteMeasure (sphUnif n) := by
  unfold sphUnif
  infer_instance

theorem normalizer_pos {n : ℕ} (ε : ℝ) (e : Sph n) :
    0 < ∫ q, zonalProfile ε e q ∂sphUnif n := by
  have : IsFiniteMeasure (sphUnif n) := finite_sph n
  have : (sphUnif n).IsOpenPosMeasure := by
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  refine integral_pos_of_integrable_nonneg_nonzero (x := e) (continuous_profile ε e)
    ((continuous_profile ε e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (profile_nonneg ε e) ?_
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖(e : Amb n)‖ = 1 by simp, one_pow]
  change Real.smoothTransition (4 * inner ℝ (e : Amb n) (e : Amb n) - 2) *
    inner ℝ (e : Amb n) (e : Amb n) *
    expNegInvGlue (1 - ‖spinProj (e : Amb n) (e : Amb n)‖ ^ 2 / ε ^ 2) ≠ 0
  rw [spinProj, he, one_smul, sub_self, norm_zero, zero_pow (by decide), zero_div, sub_zero,
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul, one_mul]
  exact (expNegInvGlue.pos_of_pos zero_lt_one).ne'

theorem continuous_density {n : ℕ} (ε : ℝ) (e : Sph n) :
    Continuous (zonalDensity ε e) :=
  (continuous_profile ε e).div_const _

end

end Zonal

open Zonal

theorem ZonalDensity.proof : ZonalDensity.Stmt := by
  intro n _ ε hε _ e
  have : IsFiniteMeasure (sphUnif n) := finite_sph n
  have hp := normalizer_pos ε e
  refine ⟨hp, (continuous_density ε e).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_, fun q => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [zonalDensity, integral_div, div_self hp.ne']
  · exact div_nonneg (profile_nonneg ε e q) hp.le
  · rw [zonalDensity, zonalDensity, profile_symm, normalizer_eq ε e q]
  · intro hd
    rw [zonalDensity, profile_eq_zero_of_chord_sq hε
      (by nlinarith [mul_pos (sub_pos.mpr hd) (show 0 < dist e q + 2 * ε by linarith)]),
      zero_div]
  · intro g
    rw [zonalDensity, zonalDensity, profile_rot, normalizer_rot]

end SigmaModel.Bg
