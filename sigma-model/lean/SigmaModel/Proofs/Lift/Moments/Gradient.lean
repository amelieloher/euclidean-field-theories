module

public import SigmaModel.Statements.Lift.Moments
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Coordinate gradients for LiftMoments, L4121–L4127.
The argument generalizes the second-moment coordinate estimates in this repository,
`SigmaModel/Proofs/Lift/Twisted/Second.lean`. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.LiftMomentProof

open Bg
noncomputable section

/-- One plane coordinate is bounded by the norm of the site's coefficient vector. -/
theorem coordinate_le {G : Type} {n : ℕ}
    (a : LiftLabel G n → ℝ) (x : G) (τ : RotPlane n) :
    |a (x, τ)| ≤ ‖liftAtSite a x‖ :=
  PiLp.norm_apply_le (liftAtSite a x) τ

/-- Bounded measurable arrays have moments of every order of their spatial gradient. -/
theorem grad_memLp {Ω : Type*} {G : Type} [MeasurableSpace Ω] [AddCommGroup G]
    {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (p : ℝ≥0∞) (step : Fin 2 → G)
    (a : Ω → LiftLabel G n → ℝ) (ha : Measurable a) (T : ℝ)
    (hT : ∀ q x, ‖liftAtSite (a q) x‖ ≤ T) (e : EdgeOf G) :
    MemLp (liftSpatialGrad step (fun x q => liftAtSite (a q) x) e) p μ := by
  have hm (x : G) : Measurable (fun q => liftAtSite (a q) x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : RotPlane n => ℝ)).measurable.comp
    exact Measurable.of_eval fun τ => (measurable_pi_apply (x,τ)).comp ha
  apply MemLp.of_bound ((hm (e.1 + step e.2)).sub (hm e.1)).aestronglyMeasurable (2*T)
  refine ae_of_all _ fun q => (norm_sub_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add (hT q (e.1 + step e.2)) (hT q e.1)

/-- Projecting and rescaling the spatial gradient bounds its square counting norm. -/
theorem grad_coordinate {Ω : Type*} {G : Type} [MeasurableSpace Ω]
    [Fintype G] [AddCommGroup G]
    {n : ℕ} (μ : Measure Ω) (p : ℝ) (step : Fin 2 → G)
    (a : Ω → LiftLabel G n → ℝ) (ha : Measurable a) (r : ℝ)
    (hr : 0 < r) (τ : RotPlane n) :
    let da := liftSpatialGrad step (fun x q => liftAtSite (a q) x)
    let ds := liftSpatialGrad step (fun x q => r⁻¹ * a q (x,τ))
    (∀ e, MemLp (da e) (ENNReal.ofReal p) μ) →
    (∀ e, MemLp (ds e) (ENNReal.ofReal p) μ) ∧
      MixedNorm.squareNorm μ p ds ≤ r⁻¹ * MixedNorm.squareNorm μ p da := by
  intro da ds hm
  have hd (e : EdgeOf G) (q : Ω) : ‖ds e q‖ ≤ r⁻¹ * ‖da e q‖ := by
    have he : ds e q = r⁻¹ * (da e q) τ := by
      unfold ds da liftSpatialGrad liftAtSite
      simp [mul_sub]
    rw [he, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (da e q) τ) (inv_nonneg.mpr hr.le)
  have hds (e : EdgeOf G) : MemLp (ds e) (ENNReal.ofReal p) μ := by
    apply ((hm e).norm.const_mul r⁻¹).mono'
    · exact ((measurable_const.mul ((measurable_pi_apply (e.1 + step e.2,τ)).comp ha)).sub
        (measurable_const.mul ((measurable_pi_apply (e.1,τ)).comp ha))).aestronglyMeasurable
    · exact ae_of_all _ (hd e)
  refine ⟨hds, ?_⟩
  have hn (e : EdgeOf G) :
      lpNorm (ds e) (ENNReal.ofReal p) μ ≤ r⁻¹ * lpNorm (da e) (ENNReal.ofReal p) μ := by
    have h := lpNorm_mono_real ((hm e).norm.const_mul r⁻¹) (hd e)
    simpa only [show (fun q => r⁻¹ * ‖da e q‖) = r⁻¹ • fun q => ‖da e q‖ from rfl,
      lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      lpNorm_norm (hm e).aestronglyMeasurable] using h
  unfold MixedNorm.squareNorm
  calc
    _ ≤ Real.sqrt (∑ e, (r⁻¹ * lpNorm (da e) (ENNReal.ofReal p) μ) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun e _ => pow_le_pow_left₀ lpNorm_nonneg (hn e) 2
    _ = _ := by
      simp_rw [mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hr.le)]

end
end SigmaModel.LiftMomentProof
