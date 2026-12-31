module

public import SigmaModel.Proofs.Lift.GaussianWindow.Tail
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment

/-!
# Tail moment of the standard sample under a covariance factor

L3973–L3979. Parameter derivatives of the angle integral use moments of the
standard sample, while the exceptional event is in the transformed coordinates.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal

namespace SigmaModel.LiftInverseSource

open Bg

noncomputable section

private theorem std_moment (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} [Fintype I],
      Integrable (fun ξ : EuclideanSpace ℝ I => (1 + ‖ξ‖) ^ q)
        (stdGaussian (EuclideanSpace ℝ I)) ∧
      (∫ ξ : EuclideanSpace ℝ I, (1 + ‖ξ‖) ^ q ∂stdGaussian _) ≤
        K * (1 + (Fintype.card I : ℝ)) ^ q := by
  obtain ⟨K, hK, h⟩ := GaussianPolynomialMoment.proof q
  refine ⟨K * 2 ^ q, by positivity, ?_⟩
  intro I _
  classical
  have hm := h (1 : Matrix I I ℝ) 1 Matrix.PosSemidef.one zero_le_one (by simp)
  rw [multivariateGaussian_zero_one] at hm
  simpa only [Real.sqrt_one, one_add_one_eq_two, mul_assoc, mul_left_comm, mul_comm]
    using hm

/-- A tail measured in transformed coordinates suppresses all fixed standard
Gaussian sample moments at half the exponential rate. -/
theorem transformed_sample_tail (q : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
      (P : Matrix I I ℝ) (R : EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (t : ℝ),
      P.PosSemidef → (∀ i, P i i ≤ C) → 0 ≤ t →
      (stdGaussian (EuclideanSpace ℝ I)).map R = gaussianCoords 0 P →
      (∫ ξ in {ξ | t < ‖R ξ‖}, (1 + ‖ξ‖) ^ q ∂stdGaussian _) ≤
        (M * (1 + (Fintype.card I : ℝ)) ^ (2 * q) + 2 * Fintype.card I) *
          Real.exp (-(t ^ 2) / (4 * C)) := by
  obtain ⟨M, hM, hMom⟩ := std_moment (2 * q)
  obtain ⟨_, _, hMom'⟩ := std_moment q
  refine ⟨M, hM, ?_⟩
  intro I _ _ P R t hP hdiag ht hLaw
  let ν := stdGaussian (EuclideanSpace ℝ I)
  let E : Set (EuclideanSpace ℝ I) := {ξ | t < ‖R ξ‖}
  let a := t ^ 2 / (4 * C)
  let f (ξ : EuclideanSpace ℝ I) := (1 + ‖ξ‖) ^ q
  let g (ξ : EuclideanSpace ℝ I) := (1 + ‖ξ‖) ^ (2 * q)
  have hE : MeasurableSet E := measurableSet_lt measurable_const R.continuous.norm.measurable
  have hf : Integrable f ν := (hMom' (I := I)).1
  have hg : Integrable g ν := (hMom (I := I)).1
  have he : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpt (ξ : EuclideanSpace ℝ I) : f ξ ≤ Real.exp (-a) * g ξ + Real.exp a := by
    have hf0 : 0 ≤ f ξ := by dsimp [f]; positivity
    have hsq : g ξ = f ξ * f ξ := by
      dsimp [g, f]
      rw [two_mul, pow_add]
    rw [hsq]
    by_cases h : f ξ ≤ Real.exp a
    · exact h.trans (le_add_of_nonneg_left (by positivity))
    · have h' : 1 ≤ Real.exp (-a) * f ξ := by
        rw [← he]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (Real.exp_nonneg _)
      have h'' := mul_le_mul_of_nonneg_right h' hf0
      rw [one_mul, mul_assoc] at h''
      exact h''.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  have htail : ν.real E ≤ 2 * Fintype.card I * Real.exp (-2 * a) := by
    have hT := LiftGaussianWindow.sup_norm_tail P hP hC ht hdiag
    have hh : ν.real E = (gaussianCoords 0 P).real {ζ | t < ‖ζ‖} := by
      rw [← hLaw, measureReal_def, measureReal_def, Measure.map_apply R.continuous.measurable
        (measurableSet_lt measurable_const continuous_norm.measurable)]
      rfl
    rw [hh]
    convert hT using 2
    dsimp [a]
    ring
  have hrestrict : (∫ ξ in E, g ξ ∂ν) ≤ ∫ ξ, g ξ ∂ν :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun ξ => by dsimp [g]; positivity) hg
  calc
    (∫ ξ in E, f ξ ∂ν) ≤ ∫ ξ in E, Real.exp (-a) * g ξ + Real.exp a ∂ν :=
      setIntegral_mono_on hf.integrableOn
        (((hg.const_mul _).add (integrable_const _)).integrableOn) hE (fun ξ _ => hpt ξ)
    _ = Real.exp (-a) * (∫ ξ in E, g ξ ∂ν) + ν.real E * Real.exp a := by
      rw [integral_add (hg.const_mul _).integrableOn (integrable_const _),
        integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ Real.exp (-a) * (∫ ξ, g ξ ∂ν) +
        (2 * Fintype.card I * Real.exp (-2 * a)) * Real.exp a := by gcongr
    _ ≤ _ := by
      have hm : (∫ ξ, g ξ ∂ν) ≤ M * (1 + (Fintype.card I : ℝ)) ^ (2 * q) :=
        (hMom (I := I)).2
      rw [mul_assoc (2 * (Fintype.card I : ℝ)), ← Real.exp_add,
        show -2 * a + a = -a by ring]
      calc
        _ ≤ Real.exp (-a) * (M * (1 + (Fintype.card I : ℝ)) ^ (2 * q)) +
            2 * Fintype.card I * Real.exp (-a) := by gcongr
        _ = _ := by
          rw [show -(t ^ 2) / (4 * C) = -a by dsimp [a]; ring]
          ring

end
end SigmaModel.LiftInverseSource
