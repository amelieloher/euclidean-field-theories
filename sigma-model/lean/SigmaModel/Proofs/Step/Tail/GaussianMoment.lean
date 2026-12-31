module

public import SigmaModel.Proofs.Bg.Gauss.Measure.CoordinateTail
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
public import SigmaModel.Proofs.Exp.Failure.Gaussian
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
public import SigmaModel.Statements.Step.Contract

/-! Gaussian polynomial moments on an exceptional site-vector event (L1820–L1823). -/

public section

namespace SigmaModel.StepTail

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-- Square moments of a polynomial of the coordinate maximum. -/
private theorem sup_square_moment (q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (cov : Matrix I I ℝ) (K : ℝ),
      cov.PosSemidef → 0 ≤ K → (∀ i, cov i i ≤ K) →
      (∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ (2 * q)) ∂Bg.gaussianCoords 0 cov) ≤
        ENNReal.ofReal (C * (1 + (Fintype.card I : ℝ)) ^ ((2 * q)) *
          (1 + Real.sqrt K) ^ ((2 * q))) := by
  obtain ⟨C, hC, h⟩ := Bg.GaussianPolynomialMoment.proof ((2 * q))
  refine ⟨C, hC, ?_⟩
  intro I _ _ cov K hcov hK hdiag
  obtain ⟨hi, hb⟩ := h cov K hcov hK hdiag
  let f (z : I → ℝ) := ENNReal.ofReal ((1 + ‖z‖) ^ (2 * q))
  have hf : Measurable f := by dsimp [f]; fun_prop
  change (∫⁻ z, f z ∂Bg.gaussianCoords 0 cov) ≤ _
  rw [Bg.gaussianCoords, lintegral_map hf (WithLp.measurable_ofLp _ _)]
  have hn (z : EuclideanSpace ℝ I) : ‖z.ofLp‖ ≤ ‖z‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact PiLp.norm_apply_le z i
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal ((1 + ‖z‖) ^ ((2 * q)))
        ∂multivariateGaussian 0 cov := by
      apply lintegral_mono
      intro z
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by linarith [hn z]) _)
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal hb

/-- A polynomial moment on any measurable event demanding a large coordinate.
The bound grows polynomially with the number of coordinates. -/
theorem coordinate_event_moment (q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] (cov : Matrix I I ℝ) (K t : ℝ),
      cov.PosSemidef → 0 < K → 0 ≤ t → (∀ i, cov i i ≤ K) →
      ∀ S : Set (I → ℝ), MeasurableSet S → (∀ z ∈ S, t < ‖z‖) →
      (∫ z in S, (1 + ‖z‖) ^ q ∂Bg.gaussianCoords 0 cov) ≤
        C * (1 + (Fintype.card I : ℝ)) ^ (q + 1) * (1 + Real.sqrt K) ^ q *
          Real.exp (-t ^ 2 / (4 * K)) := by
  obtain ⟨C, hC, hM⟩ := sup_square_moment q
  refine ⟨Real.sqrt (2 * C), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro I _ _ cov K t hcov hK ht hdiag S hS hcoord
  let μ := Bg.gaussianCoords (0 : I → ℝ) cov
  let f (z : I → ℝ) := (1 + ‖z‖) ^ q
  let D := 1 + (Fintype.card I : ℝ)
  let P := 2 * D * Real.exp (-t ^ 2 / (2 * K))
  let M := C * D ^ (2 * q) * (1 + Real.sqrt K) ^ (2 * q)
  have hD : 1 ≤ D := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hf₀ (z : I → ℝ) : 0 ≤ f z := by dsimp [f]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hmoment : (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ) ≤ ENNReal.ofReal M := by
    have he (z : I → ℝ) : f z ^ 2 = (1 + ‖z‖) ^ (2 * q) := by
      simp [f, pow_mul, Nat.mul_comm]
    simpa only [he, M, D, μ] using hM cov K hcov hK.le hdiag
  have hprob : μ S ≤ ENNReal.ofReal P := by
    unfold μ Bg.gaussianCoords
    rw [Measure.map_apply (WithLp.measurable_ofLp _ _) hS]
    refine (measure_mono ?_).trans
      ((Bg.GaussianCoordinateTail.proof cov K t hcov hK ht hdiag).trans ?_)
    · intro z hz
      change ∃ i, t ≤ |z i|
      by_contra! hnone
      have hle : ‖z.ofLp‖ ≤ t := (pi_norm_le_iff_of_nonneg ht).mpr fun i => by
        simpa only [Real.norm_eq_abs] using (hnone i).le
      exact (not_le_of_gt (hcoord _ hz)) hle
    · apply ENNReal.ofReal_le_ofReal
      dsimp [P, D]
      gcongr
      linarith
  have h := ExpFailure.weighted_event μ S hS f hf hf₀ M P hM₀ hP hmoment hprob
  have hI : Integrable f μ := Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) cov q
  rw [← ofReal_integral_eq_lintegral_ofReal hI.integrableOn
    (Filter.Eventually.of_forall hf₀)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ √P * √M)).mp h
  refine hreal.trans ?_
  have hP' : √P = √2 * √D * Real.exp (-t ^ 2 / (4 * K)) := by
    have hx : √(Real.exp (-t ^ 2 / (2 * K))) = Real.exp (-t ^ 2 / (4 * K)) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1
      ring
    dsimp [P]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * D), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hx]
  have hM' : √M = √C * D ^ q * (1 + √K) ^ q := by
    dsimp [M]
    rw [Nat.mul_comm 2 q, pow_mul, pow_mul, Real.sqrt_mul (by positivity : 0 ≤ C * (D ^ q) ^ 2),
      Real.sqrt_mul hC.le, Real.sqrt_sq (by positivity : 0 ≤ D ^ q),
      Real.sqrt_sq (by positivity : 0 ≤ (1 + √K) ^ q)]
  have hD' : √D ≤ D := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_le_one.trans hD)).mp
    rw [Real.sq_sqrt (zero_le_one.trans hD)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (zero_le_one.trans hD)]
  rw [hP', hM']
  calc
    _ ≤ (√2 * D * Real.exp (-t ^ 2 / (4 * K))) *
        (√C * D ^ q * (1 + √K) ^ q) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), pow_succ]
      ring

end SigmaModel.StepTail

