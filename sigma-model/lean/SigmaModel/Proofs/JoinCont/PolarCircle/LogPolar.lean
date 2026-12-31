module

public import SigmaModel.Statements.JoinCont.PathAssembly
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Logarithmic polar coordinates on an annulus, P2:L4158–4219

The integral over an annulus read in the coordinates `x = e^ρ (cos θ, sin θ)`, the two
coordinate derivatives of `joinPolar`, and the conformal invariance of the half Dirichlet
density. Used for `JoinContPolarEnergy` and `JoinContCircle`.
-/

public section

open MeasureTheory Set

namespace SigmaModel

namespace JoinContPolarEnergy

/-- `joinPolar` in the coordinate basis. -/
theorem polar_eq (ρ θ : ℝ) : joinPolar ρ θ = Real.exp ρ •
    (Real.cos θ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  unfold joinPolar
  congr 1
  ext i
  fin_cases i <;> simp

theorem norm_polar_eq_exp (ρ θ : ℝ) : ‖joinPolar ρ θ‖ = Real.exp ρ := by
  simp [joinPolar, norm_smul, EuclideanSpace.norm_eq]

theorem continuous_polar : Continuous fun p : ℝ × ℝ => joinPolar p.1 p.2 := by
  simp only [polar_eq]
  fun_prop

theorem hasDerivAt_polar_radius (ρ θ : ℝ) :
    HasDerivAt (fun t => joinPolar t θ) (joinPolar ρ θ) ρ := by
  simp only [polar_eq]
  exact (Real.hasDerivAt_exp ρ).smul_const _

theorem hasDerivAt_polar_angle (ρ θ : ℝ) :
    HasDerivAt (fun t => joinPolar ρ t) (joinPolar ρ (θ + Real.pi / 2)) θ := by
  simp only [polar_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_smul]
  have h := (((Real.hasDerivAt_cos θ).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add ((Real.hasDerivAt_sin θ).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).const_smul (Real.exp ρ)
  rw [neg_smul] at h
  exact h

/-- Conformal invariance of the density in logarithmic polar coordinates. -/
theorem exp_sq_mul_density (v : E2 → Amb 3) (ρ θ : ℝ) :
    Real.exp ρ ^ 2 * insertionEnergyDensity v (joinPolar ρ θ) =
      (‖fderiv ℝ v (joinPolar ρ θ) (joinPolar ρ θ)‖ ^ 2 +
        ‖fderiv ℝ v (joinPolar ρ θ) (joinPolar ρ (θ + Real.pi / 2))‖ ^ 2) / 2 := by
  unfold insertionEnergyDensity
  generalize fderiv ℝ v (joinPolar ρ θ) = L
  simp only [Fin.sum_univ_two, polar_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    map_smul, map_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  generalize L (EuclideanSpace.single 0 1) = a
  generalize L (EuclideanSpace.single 1 1) = b
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination (-(Real.exp ρ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2)) * Real.sin_sq_add_cos_sq θ

/-- Polar coordinates on an annulus of the Euclidean plane, with the angle in `(0, 2π)`. -/
private theorem integral_annulus_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 ≤ a) {f : E2 → E} (hf : ContinuousOn f (Metric.closedBall 0 b)) :
    ∫ x in joinContAnnulus a b, f x =
      ∫ r in Ioo a b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r • f (r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) := by
  set P : ℝ × ℝ → E2 := fun p => p.1 • WithLp.toLp 2 ![Real.cos p.2, Real.sin p.2] with hP
  have hPn : ∀ p : ℝ × ℝ, ‖P p‖ = |p.1| := fun p => by
    simp [hP, norm_smul, EuclideanSpace.norm_eq]
  have hPc : Continuous P := by
    have : P = fun p => p.1 • (Real.cos p.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      funext p
      simp only [hP]
      congr 1
      ext i
      fin_cases i <;> simp
    rw [this]
    fun_prop
  have hA : MeasurableSet (joinContAnnulus a b) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hΦ : ∀ p : ℝ × ℝ,
      Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm p) = P p := fun p => by
    rw [Complex.polarCoord_symm_apply]
    ext i
    fin_cases i <;> simp [hP, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have h1 : ∫ x in joinContAnnulus a b, f x =
      ∫ p in polarCoord.target, p.1 • (joinContAnnulus a b).indicator f (P p) := by
    rw [← integral_indicator hA,
      ← Complex.orthonormalBasisOneI.repr.measurePreserving.integral_comp
        Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding,
      ← Complex.integral_comp_polarCoord_symm]
    simp only [hΦ]
  have h2 : EqOn (fun p : ℝ × ℝ => p.1 • (joinContAnnulus a b).indicator f (P p))
      ((Ioo a b ×ˢ univ).indicator fun p => p.1 • f (P p)) polarCoord.target := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have e : P p ∈ joinContAnnulus a b ↔ p ∈ Ioo a b ×ˢ (univ : Set ℝ) := by
      simp [joinContAnnulus, hPn, abs_of_pos hp1]
    by_cases h : P p ∈ joinContAnnulus a b
    · simp only [indicator_of_mem h, indicator_of_mem (e.1 h)]
    · simp only [indicator_of_notMem h, indicator_of_notMem (mt e.2 h), smul_zero]
  have h3 : polarCoord.target ∩ Ioo a b ×ˢ univ = Ioo a b ×ˢ Ioo (-Real.pi) Real.pi := by
    have : Ioi (0 : ℝ) ∩ Ioo a b = Ioo a b :=
      inter_eq_right.2 fun r hr => ha.trans_lt hr.1
    rw [polarCoord_target, prod_inter_prod, inter_univ, this]
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (P p))
      (Ioo a b ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 • f (P p))
        (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
      refine continuousOn_fst.smul (hf.comp hPc.continuousOn fun p hp => ?_)
      rw [mem_closedBall_zero_iff, hPn, abs_of_nonneg (ha.trans hp.1.1)]
      exact hp.1.2
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [h1, setIntegral_congr_fun polarCoord.open_target.measurableSet h2,
    setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), h3,
    Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  have per : Function.Periodic (fun θ => r • f (P (r, θ))) (2 * Real.pi) := fun θ => by
    simp only [hP, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h := per.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
  dsimp only
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact h

/-- The integral over an annulus in logarithmic polar coordinates. -/
theorem integral_annulus_logPolar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ₀ ρ₁ : ℝ} (h : ρ₀ ≤ ρ₁) {f : E2 → E}
    (hf : ContinuousOn f (Metric.closedBall 0 (Real.exp ρ₁))) :
    ∫ x in joinContAnnulus (Real.exp ρ₀) (Real.exp ρ₁), f x =
      ∫ ρ in ρ₀..ρ₁, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp ρ ^ 2 • f (joinPolar ρ θ) := by
  have img : Real.exp '' Ioo ρ₀ ρ₁ = Ioo (Real.exp ρ₀) (Real.exp ρ₁) := by
    refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨Real.exp_lt_exp.2 hu.1, Real.exp_lt_exp.2 hu.2⟩
    · have r0 : 0 < r := (Real.exp_pos _).trans hr.1
      exact ⟨Real.log r, ⟨(Real.lt_log_iff_exp_lt r0).2 hr.1, (Real.log_lt_iff_lt_exp r0).2 hr.2⟩,
        Real.exp_log r0⟩
  rw [integral_annulus_polar (Real.exp_pos _).le hf, ← img,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn,
    intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [abs_of_pos (Real.exp_pos u), ← intervalIntegral.integral_smul]
  simp only [smul_smul, ← pow_two, joinPolar]

end JoinContPolarEnergy

end SigmaModel
