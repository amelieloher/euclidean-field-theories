module

public import KPZ.Proofs.Sec06.Covariance.CovariancePolynomial
import KPZ.Proofs.Sec06.Covariance.SignedTests

/-! Evaluation of the signed observation coefficients at the covariance
monomials, as in Step 2 of the proof of Lemma 6.10. -/

open Filter MeasureTheory Set MvPolynomial
open scoped ENNReal

namespace KPZ.CovarianceExpansion

/-- The covariance polynomial's coefficient in the common observation units,
obtained by testing each observation on its own monomial. -/
@[expose] public noncomputable def testedCoefficient (n : ℕ)
    (A : ∀ e : Fin 6 →₀ ℕ, SignedMeasure (Fin (monomialShape e).positions → Plane))
    (f : Fin 2 → Plane → ℝ) : ℝ :=
  ∑ e ∈ (covariancePolynomial n).support,
    (covariancePolynomial n).coeff e * integrateSigned (A e) (monomialPositionTest f e)

/-- A common bound for the sum of the absolute coefficients of the readout polynomial. -/
@[expose] public noncomputable def covarianceWeight (n : ℕ) : ℝ :=
  1 + ∑ e ∈ (covariancePolynomial n).support, |(covariancePolynomial n).coeff e|

public theorem covarianceWeight_pos (n : ℕ) : 0 < covarianceWeight n :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)

public theorem monomialTest_spec {l : ℝ≥0∞} {U : ℝ} (hU : 1 ≤ U)
    (f : Fin 2 → Plane → ℝ) (e : Fin 6 →₀ ℕ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, f i x ∈ Icc (0 : ℝ) U) :
    ∀ i, Measurable (monomialTest f e i) ∧ IsPeriodic l (monomialTest f e i) ∧
      ∀ x, |monomialTest f e i x| ≤ U := by
  intro i
  obtain ⟨c, hc⟩ := monomialTest_centre e i
  rw [hc f]
  refine ⟨measurable_const.sub (hf c).1, fun b hb x => by dsimp only; rw [(hf c).2.1 b hb x], ?_⟩
  intro x
  exact abs_le.mpr ⟨by linarith [((hf c).2.2 x).2], by linarith [((hf c).2.2 x).1]⟩

public theorem monomialPositionTest_spec {l : ℝ≥0∞} {U : ℝ} (hU : 1 ≤ U)
    (f : Fin 2 → Plane → ℝ) (e : Fin 6 →₀ ℕ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, f i x ∈ Icc (0 : ℝ) U) :
    Measurable (monomialPositionTest f e) ∧ IsPeriodicTest l (monomialPositionTest f e) ∧
      ∀ X, |monomialPositionTest f e X| ≤ U ^ (monomialShape e).positions :=
  productTest _ (monomialTest_spec hU f e hf)

public theorem monomial_positions_le {n : ℕ} (hn : 1 ≤ n) {e : Fin 6 →₀ ℕ}
    (he : e ∈ (covariancePolynomial n).support) :
    (monomialShape e).positions ≤ n + 1 := by
  exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _) :
    (monomialShape e).positions ≤ (monomialShape e).size).trans
      ((monomialShape_size e).trans_le ((le_totalDegree he).trans (covariancePolynomial_degree n hn)))

public theorem testedCoefficient_bound {n : ℕ} (hn : 1 ≤ n) {l : ℝ≥0∞} {U C : ℝ}
    (hU : 1 ≤ U) (hC : 0 ≤ C)
    (A : ∀ e : Fin 6 →₀ ℕ, SignedMeasure (Fin (monomialShape e).positions → Plane))
    (f : Fin 2 → Plane → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, f i x ∈ Icc (0 : ℝ) U)
    (hA : ∀ e ∈ (covariancePolynomial n).support, weightedVariation 1 (A e) ≤ ENNReal.ofReal C) :
    |testedCoefficient n A f| ≤ covarianceWeight n * (U ^ (n + 1) * C) := by
  have hU₀ := zero_le_one.trans hU
  unfold testedCoefficient
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ (covariancePolynomial n).support,
        |(covariancePolynomial n).coeff e| * (U ^ (n + 1) * C) := by
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((signed_test_bound (A e) (pow_nonneg hU₀ _) hC (monomialPositionTest_spec hU f e hf).2.2
          (hA e he)).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hU (monomial_positions_le hn he)) hC)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (mul_nonneg (pow_nonneg hU₀ _) hC)

private theorem test_sample_ae {η : Mollifier} {l : ℝ≥0∞} {d v T U : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (f : Fin 2 → Plane → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, |f i x| ≤ U)
    (hp : ∀ᵐ z ∂observationInputLaw μ P,
      ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i)) (n : ℕ) :
    (fun z => eval (covarianceCoordinates (covarianceTestValues η d v ξ T f z)
        (fun i => futureIncrement η d v ξ T i z)) (covariancePolynomial n)) =ᵐ[observationInputLaw μ P]
      fun z => ∑ e ∈ (covariancePolynomial n).support, (covariancePolynomial n).coeff e *
        observationSampleIntegral η d v ξ T (monomialShape e) (monomialPositionTest f e) z := by
  filter_upwards [hp] with z hz
  rw [eval_eq']
  exact Finset.sum_congr rfl fun e _ => congrArg ((covariancePolynomial n).coeff e * ·)
    (monomial_sample e f hf hb hz).symm

/-- The observation expansion tested on the finite covariance polynomial. -/
public theorem testedPolynomial_expansion {η : Mollifier} {l : ℝ≥0∞} {d v T U C u : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {k : ℕ}
    (hU : 1 ≤ U) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (f : Fin 2 → Plane → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, f i x ∈ Icc (0 : ℝ) U)
    (hp : ∀ᵐ z ∂observationInputLaw μ P,
      ∀ i, IsProbabilityMeasure (observationMaximiser η d v ξ T z i))
    (A : ∀ e : Fin 6 →₀ ℕ, ℕ → SignedMeasure (Fin (monomialShape e).positions → Plane))
    (hobs : ∀ e ∈ (covariancePolynomial (2 * k + 1)).support,
      ∃ ν, IsObservation η d v μ P ξ T (monomialShape e) ν ∧
        ExpansionError (weightedVariation 1) k C u ν (A e)) :
    let n := 2 * k + 1
    let V := fun z => eval (covarianceCoordinates (covarianceTestValues η d v ξ T f z)
      (fun i => futureIncrement η d v ξ T i z)) (covariancePolynomial n)
    Integrable V (observationInputLaw μ P) ∧
    |(∫ z, V z ∂observationInputLaw μ P) -
      expansionPolynomial k u (fun j => testedCoefficient n (fun e => A e j) f)| ≤
        covarianceWeight n * U ^ (n + 1) * C * u ^ (k + 1) := by
  intro n V
  have hn : 1 ≤ n := by dsimp [n]; omega
  let Q := covariancePolynomial n
  let H (e : Fin 6 →₀ ℕ) := observationSampleIntegral η d v ξ T (monomialShape e)
    (monomialPositionTest f e)
  let a (e : Fin 6 →₀ ℕ) (j : ℕ) := integrateSigned (A e j) (monomialPositionTest f e)
  let M := observationInputLaw μ P
  have hTerms (e : Fin 6 →₀ ℕ) (he : e ∈ Q.support) :
      Integrable (H e) M ∧ |(∫ z, H e z ∂M) - expansionPolynomial k u (a e)| ≤
        U ^ (monomialShape e).positions * (C * u ^ (k + 1)) := by
    obtain ⟨ν, hν, hA⟩ := hobs e he
    obtain ⟨hm, hper, hb⟩ := monomialPositionTest_spec hU f e hf
    exact observation_test_expansion hν hA hC hu (pow_pos (zero_lt_one.trans_le hU) _) hm hper hb
  have hsample : V =ᵐ[M] fun z => ∑ e ∈ Q.support, Q.coeff e * H e z :=
    test_sample_ae f (fun i => (hf i).1)
      (fun i x => by rw [abs_of_nonneg ((hf i).2.2 x).1]; exact ((hf i).2.2 x).2) hp n
  have hVi : Integrable V M :=
    (integrable_finsetSum _ (fun e he => (hTerms e he).1.const_mul (Q.coeff e))).congr hsample.symm
  have hI : (∫ z, V z ∂M) = ∑ e ∈ Q.support, Q.coeff e * ∫ z, H e z ∂M := by
    rw [integral_congr_ae hsample, integral_finsetSum _ (fun e he => (hTerms e he).1.const_mul _)]
    simp only [integral_const_mul]
  have hP : (∑ e ∈ Q.support, Q.coeff e * expansionPolynomial k u (a e)) =
      expansionPolynomial k u (fun j => testedCoefficient n (fun e => A e j) f) := by
    unfold expansionPolynomial
    simp only [smul_eq_mul, testedCoefficient, Finset.mul_sum, ← mul_assoc, a, Q]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
    rw [mul_comm ((covariancePolynomial n).coeff e)]
  refine ⟨hVi, ?_⟩
  rw [show (∫ z, V z ∂observationInputLaw μ P) = ∫ z, V z ∂M from rfl, hI, ← hP,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ Q.support, |Q.coeff e| * (U ^ (n + 1) * (C * u ^ (k + 1))) := by
      apply Finset.sum_le_sum
      intro e he
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hTerms e he).2.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hU (monomial_positions_le hn he))
          (mul_nonneg hC (pow_nonneg hu _)))) (abs_nonneg _)
    _ ≤ covarianceWeight n * (U ^ (n + 1) * (C * u ^ (k + 1))) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    _ = _ := by ring

end KPZ.CovarianceExpansion
