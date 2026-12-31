module

public import SigmaModel.Proofs.Bg.Gauss.Measure.CoordinateTail
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
public import SigmaModel.Proofs.Exp.Failure.Gaussian
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-! Gaussian moments on the complement of a coordinate maximum event (L1820–L1823). -/

public section

namespace SigmaModel.MovedLongAux

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

private theorem ofLp_norm_le {I : Type} [Fintype I] (z : EuclideanSpace ℝ I) :
    ‖z.ofLp‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact PiLp.norm_apply_le z i

/-- Supremum norm moments of the Gaussian in ordinary coordinates. -/
theorem gaussian_sup_moment (q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (S : Matrix I I ℝ) (K : ℝ),
      S.PosSemidef → 0 ≤ K → (∀ i, S i i ≤ K) →
      Integrable (fun z : I → ℝ => (1 + ‖z‖) ^ q) (Bg.gaussianCoords 0 S) ∧
        (∫ z, (1 + ‖z‖) ^ q ∂Bg.gaussianCoords 0 S) ≤
          C * (1 + (Fintype.card I : ℝ)) ^ q * (1 + √K) ^ q := by
  obtain ⟨C, hC, h⟩ := Bg.GaussianPolynomialMoment.proof q
  refine ⟨C, hC, ?_⟩
  intro I _ _ S K hS hK hdiag
  obtain ⟨hI, hbound⟩ := h S K hS hK hdiag
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) S
  let f := fun z : I → ℝ => (1 + ‖z‖) ^ q
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hmap : Measure.map WithLp.ofLp μ = Bg.gaussianCoords 0 S := by rfl
  have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) :=
    WithLp.measurable_ofLp _ _
  have hle (z : EuclideanSpace ℝ I) : f z.ofLp ≤ (1 + ‖z‖) ^ q :=
    pow_le_pow_left₀ (by dsimp [f]; positivity) (add_le_add_right (ofLp_norm_le z) 1) _
  have hi : Integrable (f ∘ WithLp.ofLp) μ := by
    apply hI.mono' (hf.measurable.comp hm).aestronglyMeasurable
    filter_upwards [] with z
    rw [Function.comp_apply, Real.norm_of_nonneg (by dsimp [f]; positivity)]
    exact hle z
  have hfI := (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr hi
  refine ⟨hmap ▸ hfI, ?_⟩
  change (∫ z, f z ∂Bg.gaussianCoords 0 S) ≤ _
  rw [← hmap, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact (integral_mono hi hI hle).trans hbound

/-- The polynomial moment on a coordinate-tail event has a dimension-polynomial
prefactor and a Gaussian exponential tail. -/
theorem gaussian_sup_tail (q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (S : Matrix I I ℝ) (K t : ℝ),
      S.PosSemidef → 0 < K → 0 ≤ t → (∀ i, S i i ≤ K) →
      (∫ z in {z : I → ℝ | t < ‖z‖}, (1 + ‖z‖) ^ q ∂Bg.gaussianCoords 0 S) ≤
        C * (1 + (Fintype.card I : ℝ)) ^ (q + 1) * (1 + √K) ^ q *
          Real.exp (-t ^ 2 / (4 * K)) := by
  obtain ⟨C, hC, hm⟩ := gaussian_sup_moment (2 * q)
  refine ⟨√(2 * C), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro I _ _ S K t hS hK ht hdiag
  let μ := Bg.gaussianCoords (0 : I → ℝ) S
  let E := {z : I → ℝ | t < ‖z‖}
  let f := fun z : I → ℝ => (1 + ‖z‖) ^ q
  let D := 1 + (Fintype.card I : ℝ)
  have hD : 1 ≤ D := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf₀ (z : I → ℝ) : 0 ≤ f z := by dsimp [f]; positivity
  obtain ⟨hi, hb⟩ := hm S K hS hK.le hdiag
  have hf2 : (fun z => f z ^ 2) = fun z : I → ℝ => (1 + ‖z‖) ^ (2 * q) := by
    funext z
    simp [f, pow_mul, Nat.mul_comm 2 q]
  have hmoment : (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ) ≤
      ENNReal.ofReal (C * D ^ (2 * q) * (1 + √K) ^ (2 * q)) := by
    have he (z : I → ℝ) := congrFun hf2 z
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  have hprob : μ E ≤ ENNReal.ofReal (2 * (Fintype.card I : ℝ) *
      Real.exp (-(t ^ 2) / (2 * K))) := by
    unfold μ Bg.gaussianCoords
    rw [Measure.map_apply (WithLp.measurable_ofLp _ _) hE]
    refine (measure_mono ?_).trans (Bg.GaussianCoordinateTail.proof S K t hS hK ht hdiag)
    intro z hz
    change t < ‖z.ofLp‖ at hz
    change ∃ i, t ≤ |z i|
    by_contra! h
    have hle : ‖z.ofLp‖ ≤ t := (pi_norm_le_iff_of_nonneg ht).mpr fun i => by
      simpa only [Real.norm_eq_abs] using (h i).le
    exact (not_le_of_gt hz) hle
  let P := 2 * D * Real.exp (-(t ^ 2) / (2 * K))
  let M := C * D ^ (2 * q) * (1 + √K) ^ (2 * q)
  have hP : 0 ≤ P := by dsimp [P, D]; positivity
  have hM : 0 ≤ M := by dsimp [M, D]; positivity
  have hbound := ExpFailure.weighted_event μ E hE f hf.measurable hf₀ M P hM hP hmoment
    (hprob.trans (ENNReal.ofReal_le_ofReal (by dsimp [P, D]; gcongr; linarith)))
  have hfI := Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) S q
  rw [← ofReal_integral_eq_lintegral_ofReal hfI.integrableOn
    (Filter.Eventually.of_forall hf₀)] at hbound
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ √P * √M)).mp hbound
  refine hreal.trans ?_
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hK₀ : 0 ≤ 1 + √K := by positivity
  have he : √P * √M = √(2 * C) * √D * D ^ q * (1 + √K) ^ q *
      Real.exp (-t ^ 2 / (4 * K)) := by
    have hexp : √(Real.exp (-t ^ 2 / (2 * K))) =
        Real.exp (-t ^ 2 / (4 * K)) := by
      have h₁ : 0 ≤ Real.exp (-t ^ 2 / (4 * K)) := Real.exp_nonneg _
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) h₁).mp
      rw [Real.sq_sqrt (Real.exp_nonneg _), ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hMd : √M = √C * D ^ q * (1 + √K) ^ q := by
      dsimp [M]
      rw [Nat.mul_comm 2 q, pow_mul, pow_mul,
        Real.sqrt_mul (by positivity : 0 ≤ C * (D ^ q) ^ 2),
        Real.sqrt_mul hC.le, Real.sqrt_sq (pow_nonneg hD₀ _), Real.sqrt_sq (pow_nonneg hK₀ _)]
    have hPd : √P = √2 * √D * Real.exp (-t ^ 2 / (4 * K)) := by
      dsimp [P]
      rw [Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) * D),
        Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), hexp]
    rw [hMd, hPd, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    ring

  rw [he, pow_succ]
  have hsD : √D ≤ D := by
    rw [Real.sqrt_le_iff]
    exact ⟨hD₀, by nlinarith [mul_nonneg hD₀ (sub_nonneg.mpr hD)]⟩
  calc
    _ ≤ √(2 * C) * D * D ^ q * (1 + √K) ^ q * Real.exp (-t ^ 2 / (4 * K)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsD (Real.sqrt_nonneg _)) (by positivity)) (by positivity))
        (Real.exp_nonneg _)
    _ = _ := by dsimp [D]; ring

end SigmaModel.MovedLongAux

