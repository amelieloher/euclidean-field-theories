module

public import SigmaModel.Proofs.Tools.AngleGrowth.Growth
public import SigmaModel.Proofs.Bg.Gauss.Measure.CoordinateTail

/-!
Gaussian coordinate and tail moments for `LiftGaussianWindow` (L3967–L3979).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace SigmaModel.LiftGaussianWindow

open Bg Bg.Homotopy Tools

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The first absolute moment of one centered coordinate is independent of the dimension. -/
theorem coordinate_abs_moment (P : Matrix I I ℝ) (hP : P.PosSemidef)
    {C : ℝ} (i : I) (hi : P i i ≤ C) :
    Integrable (fun ζ : I → ℝ => |ζ i|) (gaussianCoords 0 P) ∧
    (∫ ζ, |ζ i| ∂gaussianCoords 0 P) ≤ 1 + C := by
  let ν := gaussianCoords (0 : I → ℝ) P
  have hmap : ν.map (fun ζ => ζ i) = gaussianReal 0 (P i i).toNNReal := by
    change (gaussianCoords 0 P).map (fun ζ => ζ i) = _
    rw [gaussianCoords, WithLp.toLp_zero, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (measurePreserving_eval_multivariateGaussian (μ := 0) hP (i := i)).map_eq
  have hc : Continuous (fun ζ : I → ℝ => ζ i) := continuous_apply i
  have hI : Integrable (fun ζ : I → ℝ => |ζ i|) ν :=
    (gaussian_power_integrable 0 P 1).mono' hc.abs.aestronglyMeasurable
      (ae_of_all _ fun ζ => by
        simpa only [Real.norm_eq_abs, abs_abs, pow_one] using
          (norm_le_pi_norm ζ i).trans (le_add_of_nonneg_left zero_le_one))
  have hJ : Integrable (fun ζ : I → ℝ => (ζ i) ^ 2) ν :=
    (gaussian_power_integrable 0 P 2).mono' (hc.pow 2).aestronglyMeasurable
      (ae_of_all _ fun ζ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((norm_le_pi_norm ζ i).trans (le_add_of_nonneg_left zero_le_one)) _)
  have hvar : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (P i i).toNNReal) = P i i := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := (P i i).toNNReal)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa [Real.coe_toNNReal _ hP.diag_nonneg] using h
  have he : (∫ ζ : I → ℝ, (ζ i) ^ 2 ∂ν) = P i i := by
    rw [← hvar, ← hmap]
    exact (integral_map hc.measurable.aemeasurable
      (f := fun x : ℝ => x ^ 2) (continuous_id.pow 2).aestronglyMeasurable).symm
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ ζ : I → ℝ, 1 + (ζ i) ^ 2 ∂ν :=
      integral_mono hI ((integrable_const _).add hJ) fun ζ => by
        nlinarith [sq_nonneg (|ζ i| - 1), sq_abs (ζ i)]
    _ = 1 + P i i := by rw [integral_add (integrable_const _) hJ, he]; simp
    _ ≤ _ := by linarith

/-- The coordinate sup norm of a centered Gaussian has a union-bound tail. -/
theorem sup_norm_tail (P : Matrix I I ℝ) (hP : P.PosSemidef)
    {C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t) (hdiag : ∀ i, P i i ≤ C) :
    (gaussianCoords 0 P).real {ζ | t < ‖ζ‖} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-(t ^ 2) / (2 * C)) := by
  have hmeas : MeasurableSet {ζ : I → ℝ | t < ‖ζ‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hle : gaussianCoords 0 P {ζ | t < ‖ζ‖} ≤
      ENNReal.ofReal (2 * (Fintype.card I : ℝ) * Real.exp (-(t ^ 2) / (2 * C))) := by
    have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).continuous.measurable
    rw [gaussianCoords, WithLp.toLp_zero, Measure.map_apply hm hmeas]
    refine (measure_mono ?_).trans (GaussianCoordinateTail.proof P C t hP hC ht hdiag)
    intro x hx
    by_contra hn
    change ¬ ∃ i, t ≤ |x i| at hn
    push Not at hn
    have hnorm : ‖x.ofLp‖ ≤ t := (pi_norm_le_iff_of_nonneg ht).2 fun i =>
      le_of_lt (hn i)
    exact (not_lt_of_ge hnorm) hx
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Polynomial moments on a Gaussian sup-norm tail lose only half the exponential rate. -/
theorem sup_norm_tail_moment (q : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (P : Matrix I I ℝ) (t : ℝ), P.PosSemidef → 0 ≤ t → (∀ i, P i i ≤ C) →
      (∫ ζ in {ζ | t < ‖ζ‖}, (1 + ‖ζ‖) ^ q ∂gaussianCoords 0 P) ≤
        (M * (1 + (Fintype.card I : ℝ)) ^ (2 * q) + 2 * Fintype.card I) *
          Real.exp (-(t ^ 2) / (4 * C)) := by
  obtain ⟨N, hN, hMom⟩ := gaussianCoords_polynomial_moment (2 * q)
  refine ⟨N * (1 + Real.sqrt C) ^ (2 * q), by positivity, ?_⟩
  intro J _ _ P t hP ht hdiag
  let ν := gaussianCoords (0 : J → ℝ) P
  let E : Set (J → ℝ) := {ζ | t < ‖ζ‖}
  let a := t ^ 2 / (4 * C)
  let g (ζ : J → ℝ) := (1 + ‖ζ‖) ^ q
  let G (ζ : J → ℝ) := (1 + ‖ζ‖) ^ (2 * q)
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hg : Integrable g ν := gaussian_power_integrable 0 P q
  have hG : Integrable G ν := gaussian_power_integrable 0 P (2 * q)
  have he : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpt (ζ : J → ℝ) : g ζ ≤ Real.exp (-a) * G ζ + Real.exp a := by
    have hg0 : 0 ≤ g ζ := by dsimp [g]; positivity
    have hG0 : G ζ = g ζ * g ζ := by dsimp [G, g]; rw [mul_comm 2 q, pow_mul, pow_two]
    rw [hG0]
    by_cases h : g ζ ≤ Real.exp a
    · exact h.trans (le_add_of_nonneg_left (by positivity))
    · have h' : 1 ≤ Real.exp (-a) * g ζ := by
        rw [← he]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (Real.exp_nonneg _)
      have h'' := mul_le_mul_of_nonneg_right h' hg0
      rw [one_mul, mul_assoc] at h''
      exact h''.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  have htail : ν.real E ≤ 2 * Fintype.card J * Real.exp (-2 * a) := by
    have h := sup_norm_tail P hP hC ht hdiag
    have ha : -(t ^ 2) / (2 * C) = -2 * a := by
      dsimp [a]
      field_simp
      ring
    rw [ha] at h
    exact h
  have hrestrict : (∫ ζ in E, G ζ ∂ν) ≤ ∫ ζ, G ζ ∂ν :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun ζ => by dsimp [G]; positivity) hG
  calc
    _ ≤ ∫ ζ in E, Real.exp (-a) * G ζ + Real.exp a ∂ν :=
      setIntegral_mono_on hg.integrableOn
        (((hG.const_mul _).add (integrable_const _)).integrableOn) hE (fun ζ _ => hpt ζ)
    _ = Real.exp (-a) * (∫ ζ in E, G ζ ∂ν) + ν.real E * Real.exp a := by
      rw [integral_add (hG.const_mul _).integrableOn (integrable_const _),
        integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ Real.exp (-a) * (∫ ζ, G ζ ∂ν) +
        (2 * Fintype.card J * Real.exp (-2 * a)) * Real.exp a := by
      gcongr
    _ ≤ _ := by
      have hm := hMom P C hP hC.le hdiag
      change (∫ ζ, G ζ ∂ν) ≤ _ at hm
      rw [mul_assoc (2 * (Fintype.card J : ℝ)), ← Real.exp_add,
        show -2 * a + a = -a by ring]
      calc
        _ ≤ Real.exp (-a) * (N * (1 + (Fintype.card J : ℝ)) ^ (2 * q) *
            (1 + Real.sqrt C) ^ (2 * q)) + 2 * Fintype.card J * Real.exp (-a) := by
          gcongr
        _ = _ := by
          rw [show -(t ^ 2) / (4 * C) = -a by dsimp [a]; ring]
          ring

end SigmaModel.LiftGaussianWindow
