module

public import SigmaModel.Proofs.Step.WindowRetained.WickMoment

/-! All retained coefficients are finite polynomial Gaussian moments, L2038–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory

variable {G G' : Type}

private theorem coe_sub (p q : MvPolynomial (Sym2 (Leg G G')) ℝ) :
    ((p - q : MvPolynomial (Sym2 (Leg G G')) ℝ) : Gram G G') =
      (p : Gram G G') - (q : Gram G G') :=
  MvPolynomial.coeToMvPowerSeries.ringHom.map_sub p q

private theorem coe_neg (p : MvPolynomial (Sym2 (Leg G G')) ℝ) :
    ((-p : MvPolynomial (Sym2 (Leg G G')) ℝ) : Gram G G') = -(p : Gram G G') :=
  MvPolynomial.coeToMvPowerSeries.ringHom.map_neg p

private theorem coe_sum {ι : Type*} (S : Finset ι)
    (p : ι → MvPolynomial (Sym2 (Leg G G')) ℝ) :
    ((∑ i ∈ S, p i : MvPolynomial (Sym2 (Leg G G')) ℝ) : Gram G G') =
      ∑ i ∈ S, (p i : Gram G G') := by
  let L : MvPolynomial (Sym2 (Leg G G')) ℝ →+* Gram G G' :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  exact map_sum L p S

/-- The Wick covariance of polynomials is again a polynomial. -/
theorem gramCov_polynomial (n : ℕ) (C : G → G → ℝ)
    (p q : MvPolynomial (Sym2 (Leg G G')) ℝ) :
    gramCov n C (p : Gram G G') (q : Gram G G') =
      ((polyMean n C (p * q) - polyMean n C p * polyMean n C q :
        MvPolynomial (Sym2 (Leg G G')) ℝ) : Gram G G') := by
  unfold gramCov
  rw [← MvPolynomial.coe_mul, gramMean_polynomial, gramMean_polynomial,
    gramMean_polynomial, ← MvPolynomial.coe_mul]
  rw [coe_sub]

variable [AddCommGroup G] [AddCommGroup G']

/-- One coefficient of the retained logarithm is the corresponding finite polynomial
combination of Wick means and covariances. -/
theorem windowMoment_polynomial (I : FormalInput G G') (J : Finset (Leg G G'))
    (B : Finset G') (Y : G') (j : ℕ) (p : G' → ℕ → MvPolynomial (Sym2 (Leg G G')) ℝ)
    (hp : ∀ o k, k ≤ j → (p o k : Gram G G') = (I.term k o).inWindow J) :
    I.windowMoment J B Y j =
      ((-polyMean I.n I.ops.cov (p Y j) - (1 / 2 : ℝ) •
      ∑ Z ∈ B, ∑ a ∈ antidiagonal j,
        (polyMean I.n I.ops.cov (p Y a.1 * p Z a.2) -
          polyMean I.n I.ops.cov (p Y a.1) * polyMean I.n I.ops.cov (p Z a.2)) :
        MvPolynomial (Sym2 (Leg G G')) ℝ) : Gram G G') := by
  unfold FormalInput.windowMoment FormalInput.avgNoise
  rw [coe_sub, coe_neg, MvPolynomial.coe_smul, ← hp Y j le_rfl, gramMean_polynomial]
  congr 1
  congr 1
  rw [coe_sum]
  apply sum_congr rfl
  intro Z _
  rw [coe_sum]
  apply sum_congr rfl
  intro a ha
  have hj := mem_antidiagonal.mp ha
  rw [← hp Y a.1 (by omega), ← hp Z a.2 (by omega), gramCov_polynomial]

/-- The full finite-window coefficient is the sum of negative means and half
negative ordered covariances, in one Gaussian law and at a single external field. -/
theorem finite_window_moment {A : Type} [Fintype A] [DecidableEq A]
    (I : FormalInput G G') (J : Finset (Leg G G')) (B : Finset G') (Y : G') (j : ℕ)
    (f : A → G) (hf : Function.Injective f)
    (hC : (Matrix.of fun a b : A => I.ops.cov (f a) (f b)).PosSemidef)
    (e : Amb I.n) (v : G' → Amb I.n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (p : G' → ℕ → MvPolynomial (Sym2 (Leg A G')) ℝ)
    (hp : ∀ o k, k ≤ j →
      (MvPolynomial.rename (noiseLetterMap f) (p o k) : Gram G G') =
        (I.term k o).inWindow J)
    (W : (A × Fin I.n → ℝ) → G → Amb I.n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => z (a, i))) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => I.ops.cov (f a) (f b)) (1 : Matrix (Fin I.n) (Fin I.n) ℝ))
    let F := fun o k z => ((I.term k o).inWindow J).eval (legValue e v (W z))
    (I.windowMoment J B Y j).eval (legValue e v 0) =
      -(∫ z, F Y j z ∂μ) - (1 / 2 : ℝ) * ∑ Z ∈ B, ∑ a ∈ antidiagonal j,
        ((∫ z, F Y a.1 z * F Z a.2 z ∂μ) -
          (∫ z, F Y a.1 z ∂μ) * (∫ z, F Z a.2 z ∂μ)) := by
  classical
  dsimp only
  let P := fun o k => MvPolynomial.rename (noiseLetterMap f) (p o k)
  rw [windowMoment_polynomial I J B Y j P hp, eval_polynomial]
  simp only [map_sub, map_neg, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
  have hM := (finite_noise_mean f hf I.ops.cov hC e v he hv (p Y j) W hW).2
  rw [gramMean_polynomial, hp Y j le_rfl, eval_polynomial] at hM
  rw [← hM]
  congr 1
  congr 1
  apply sum_congr rfl
  intro Z _
  apply sum_congr rfl
  intro a ha
  have hj := mem_antidiagonal.mp ha
  have hcov := (finite_noise_cov f hf I.ops.cov hC e v he hv
    (p Y a.1) (p Z a.2) W hW).2
  rw [gramCov_polynomial, hp Y a.1 (by omega), hp Z a.2 (by omega), eval_polynomial] at hcov
  simpa only [map_sub, map_mul] using hcov.symm

end SigmaModel.WindowRetained


