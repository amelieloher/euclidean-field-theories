module

public import Phi44.Proofs.S1011.Cov.TorusDensity
public import Phi44.Proofs.S1011.Cov.PositionPeriodicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Real.Pi.Bounds

/-! Measurable periodic spectral versions and Fourier inversion for the
difference in paper lines 3172–3175. -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex

/-- An everywhere measurable version for the real-coordinate slice and
partition arguments. -/
public theorem covariance_measurable_spectral {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) :
    ∃ G' : (Fin 4 → ℝ) → ℝ, Measurable G' ∧ IsCriticalSpectralDensity g G' := by
  obtain ⟨H, hH, _, he⟩ := covariance_exists_torus_density hG.1
  let G' := H ∘ covariance_momentumQuotient
  have hm : Measurable G' := hH.comp
    (Measurable.of_eval fun i => AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _))
  change G' =ᵐ[volume.restrict brillouinZone] G at he
  refine ⟨G', hm, hG.1.congr he.symm, ?_, ?_⟩
  · intro j p
    have hh : covariance_momentumQuotient (p + (2 * Real.pi) • momentumUnit j) =
        covariance_momentumQuotient p := by
      funext i
      by_cases hi : i = j
      · subst i
        change (((p j + (2 * Real.pi) * momentumUnit j j) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
          ((p j / (2 * Real.pi) : ℝ) : UnitAddCircle)
        have hπ : 2 * Real.pi ≠ 0 := by positivity
        rw [show momentumUnit j j = 1 by simp [momentumUnit], mul_one, add_div, div_self hπ,
          AddCircle.coe_add, show ((1 : ℝ) : UnitAddCircle) = 0 by
            rw [AddCircle.coe_eq_zero_iff]
            exact ⟨1, one_zsmul _⟩, add_zero]
      · change (((p i + (2 * Real.pi) * momentumUnit j i) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
          ((p i / (2 * Real.pi) : ℝ) : UnitAddCircle)
        simp [momentumUnit, Pi.single_eq_of_ne hi]
    exact congrArg H hh
  · intro x
    rw [hG.2.2 x]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with p hp
    exact congrArg (fun r : ℝ => exp (I * (momentumDot p x : ℂ)) * (r : ℂ)) hp.symm

private theorem phase_bdd (x : Site) (p : Fin 4 → ℝ) : ‖exp (I * (momentumDot p x : ℂ))‖ ≤ 1 := by
  rw [mul_comm I, norm_exp_ofReal_mul_I]

private theorem phase_continuous (x : Site) :
    Continuous (fun p : Fin 4 → ℝ => exp (I * (momentumDot p x : ℂ))) := by
  unfold momentumDot
  fun_prop

/-- Fourier inversion of the residual, including integrability of both
terms and the normalization of the real Green function. -/
public theorem covariance_position_fourier {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G)
    (hfree : IntegrableOn (fun p : Fin 4 → ℝ => (latticeSymbol p)⁻¹) brillouinZone)
    (a : ℝ) (x : Site) :
    let F (p : Fin 4 → ℝ) := exp (I * (momentumDot p x : ℂ)) * ((G p - a * (latticeSymbol p)⁻¹ : ℝ) : ℂ)
    IntegrableOn F brillouinZone ∧
      (∀ k : Site, Function.Periodic F (covariance_periodShift k)) ∧
      |twoPoint g x - a * latticeGreen x| ≤ ‖∫ p in brillouinZone, F p‖ := by
  let F₁ (p : Fin 4 → ℝ) := exp (I * (momentumDot p x : ℂ)) * (G p : ℂ)
  let F₀ (p : Fin 4 → ℝ) := exp (I * (momentumDot p x : ℂ)) * ((latticeSymbol p)⁻¹ : ℝ)
  let c := (2 * Real.pi)⁻¹ ^ 4
  have hI₁ : IntegrableOn F₁ brillouinZone := hG.1.ofReal.bdd_mul
    (phase_continuous x).aestronglyMeasurable (Eventually.of_forall (phase_bdd x))
  have hI₀ : IntegrableOn F₀ brillouinZone := hfree.ofReal.bdd_mul
    (phase_continuous x).aestronglyMeasurable (Eventually.of_forall (phase_bdd x))
  dsimp only
  have he (p : Fin 4 → ℝ) :
      exp (I * (momentumDot p x : ℂ)) * ((G p - a * (latticeSymbol p)⁻¹ : ℝ) : ℂ) =
        F₁ p - (a : ℂ) * F₀ p := by
    simp only [F₁, F₀, ofReal_sub, ofReal_mul]
    ring
  refine ⟨by simp_rw [he]; exact hI₁.sub (hI₀.const_mul _), ?_, ?_⟩
  · intro k p
    dsimp only
    have hp := covariance_fourier_phase_periodic x k p
    dsimp only at hp
    rw [hp, covariance_periodic_lattice hG.2.1 k p,
      covariance_latticeSymbol_periodic k p]
  have h₀ : (∫ p in brillouinZone, F₀ p).re =
      ∫ p in brillouinZone, Real.cos (momentumDot p x) / latticeSymbol p := by
    calc
      _ = ∫ p in brillouinZone, (F₀ p).re := (integral_re hI₀).symm
      _ = _ := ?_
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    dsimp only [F₀]
    rw [mul_comm I, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, exp_ofReal_mul_I_re,
      div_eq_mul_inv]
  have h₁ : twoPoint g x = c * (∫ p in brillouinZone, F₁ p).re := by
    simpa only [c, F₁, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] using congrArg re (hG.2.2 x)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by
    have hh : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three])
    exact (pow_le_pow_left₀ (by positivity) hh 4).trans_eq (one_pow _)
  simp_rw [he]
  rw [integral_sub hI₁ (hI₀.const_mul _), integral_const_mul]
  have hs : twoPoint g x - a * latticeGreen x =
      c * ((∫ p in brillouinZone, F₁ p) - (a : ℂ) * ∫ p in brillouinZone, F₀ p).re := by
    rw [h₁, latticeGreen, ← h₀, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    dsimp only [c]
    ring
  rw [hs, abs_mul, abs_of_nonneg hc]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc₁).trans (abs_re_le_norm _)

end Phi44.Proofs
