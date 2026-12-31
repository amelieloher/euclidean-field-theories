module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # DriftFiniteStability, L2476–L2484. Gaussian dilation via Wick integration by parts. -/

public section

open MeasureTheory Finset Matrix MvPolynomial

namespace SigmaModel.DriftFiniteStabilityAux

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose] def quadraticPoly (P : Matrix ι ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i, ∑ j, C (P i j / 2) * (X i * X j)

omit [DecidableEq ι] in
theorem quadraticPoly_homogeneous (P : Matrix ι ι ℝ) :
    (quadraticPoly P).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  exact ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)).C_mul _

private theorem wick_precision (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (p : MvPolynomial ι ℝ) (i : ι) :
    (∑ j, P i j * ∫ z, z j * p.eval z ∂Bg.gaussianCoords 0 P⁻¹) =
      ∫ z, (pderiv i p).eval z ∂Bg.gaussianCoords 0 P⁻¹ := by
  simp_rw [(Bg.WickStep.proof P⁻¹ _ p hP.inv.posSemidef).2, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul, ← Matrix.mul_apply]
  rw [Matrix.mul_nonsing_inv P hP.det_pos.ne'.isUnit]
  simp [Matrix.one_apply]

theorem quadratic_moment (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (p : MvPolynomial ι ℝ) {m : ℕ} (hp : p.IsHomogeneous m) :
    (∫ z, (quadraticPoly P).eval z * p.eval z ∂Bg.gaussianCoords 0 P⁻¹) =
      ((Fintype.card ι : ℝ) + m) / 2 * ∫ z, p.eval z ∂Bg.gaussianCoords 0 P⁻¹ := by
  let μ := Bg.gaussianCoords 0 P⁻¹
  have hi (q : MvPolynomial ι ℝ) : Integrable (fun z => q.eval z) μ :=
    Bg.WickStep.integrableEval _ _
  have h (z : ι → ℝ) :
      (quadraticPoly P).eval z * p.eval z =
        (∑ i, ∑ j, P i j * (z j * (X i * p).eval z)) / 2 := by
    simp only [quadraticPoly, map_sum, map_mul, eval_C, eval_X, sum_mul,
      div_eq_mul_inv]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [integral_div, integral_finsetSum _]
  · have he (i : ι) :
        (∫ z, ∑ j, P i j * (z j * (X i * p).eval z) ∂μ) =
          ∫ z, (pderiv i (X i * p)).eval z ∂μ := by
      rw [integral_finsetSum _]
      · simp_rw [integral_const_mul]
        exact wick_precision P hP _ i
      · intro j _
        have hh := (hi (X j * (X i * p))).const_mul (P i j)
        simpa only [eval_mul, eval_X] using hh
    change (∑ i, ∫ z, ∑ j, P i j * (z j * (X i * p).eval z) ∂μ) / 2 = _
    rw [sum_congr rfl (fun i _ => he i)]
    rw [← integral_finsetSum _ (fun i _ => hi (pderiv i (X i * p)))]
    have hh (z : ι → ℝ) :
        (∑ i, (pderiv i (X i * p)).eval z) =
          ((Fintype.card ι : ℝ) + m) * p.eval z := by
      simp only [Derivation.leibniz, map_add, smul_eq_mul, eval_mul, pderiv_X,
        Pi.single_eq_same, eval_X, mul_one, Finset.sum_add_distrib]
      have hd := congrArg (eval z) hp.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at hd
      rw [hd]
      simp [add_mul, nsmul_eq_mul, add_comm]
    simp_rw [hh, integral_const_mul]
    ring
  · intro i _
    apply integrable_finsetSum
    intro j _
    have hh := (hi (X j * (X i * p))).const_mul (P i j)
    simpa only [eval_mul, eval_X] using hh

/-- Expectation of a polynomial under the coordinate Gaussian. -/
@[expose] def polyMean (S : Matrix ι ι ℝ) : MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ z, p.eval z ∂Bg.gaussianCoords 0 S
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (Bg.WickStep.integrableEval S p) (Bg.WickStep.integrableEval S q)
  map_smul' c p := by
    simp only [smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

theorem polyMean_apply (S : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) :
    polyMean S p = ∫ z, p.eval z ∂Bg.gaussianCoords 0 S := rfl

theorem polyMean_quadratic (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (p : MvPolynomial ι ℝ) {m : ℕ} (hp : p.IsHomogeneous m) :
    polyMean P⁻¹ (quadraticPoly P * p) =
      ((Fintype.card ι : ℝ) + m) / 2 * polyMean P⁻¹ p := by
  simp only [polyMean_apply, eval_mul]
  exact quadratic_moment P hP p hp

theorem polyMean_one (S : Matrix ι ι ℝ) : polyMean S 1 = 1 := by
  simp [polyMean_apply]

theorem logCoeffs_polynomials (S : Matrix ι ι ℝ) (p q : MvPolynomial ι ℝ) :
    driftFiniteLogCoeffs (Bg.gaussianCoords 0 S) (fun z => p.eval z) (fun z => q.eval z) =
      (-polyMean S p, -polyMean S q + (polyMean S (p ^ 2) - (polyMean S p) ^ 2) / 2) := by
  simp [driftFiniteLogCoeffs, polyMean_apply, eval_pow]

theorem logCoeffs_dilation (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (U V Y : MvPolynomial ι ℝ) (hU : U.IsHomogeneous 2) (hV : V.IsHomogeneous 4)
    (α ζ : ℝ) :
    let Q := quadraticPoly P
    let μ := Bg.gaussianCoords 0 P⁻¹
    let B := driftFiniteLogCoeffs μ (fun z => (U + V + α • Q).eval z)
      (fun z => (Y + ζ • Q + α • V).eval z)
    let W := driftFiniteLogCoeffs μ (fun z => (U + V).eval z) (fun z => Y.eval z)
    let l := (Fintype.card ι : ℝ) / 2
    B = (W.1 - l * α, W.2 - W.1 * α - l * (ζ - α ^ 2 / 2)) := by
  intro Q μ B W l
  let M := polyMean P⁻¹
  have hQ : M Q = l := by
    have h := polyMean_quadratic P hP 1 (isHomogeneous_one ι ℝ)
    simpa [M, Q, l, polyMean_one] using h
  have hQQ : M (Q ^ 2) = (l + 1) * l := by
    have h := polyMean_quadratic P hP Q (quadraticPoly_homogeneous P)
    change M (Q * Q) = _ at h
    rw [← pow_two, hQ] at h
    dsimp [l]
    convert h using 1
    ring
  have hQU : M (Q * U) = (l + 1) * M U := by
    have h := polyMean_quadratic P hP U hU
    change M (Q * U) = _ at h
    dsimp [l]
    linear_combination h
  have hQV : M (Q * V) = (l + 2) * M V := by
    have h := polyMean_quadratic P hP V hV
    change M (Q * V) = _ at h
    dsimp [l]
    linear_combination h
  have he : (U + V + α • Q) ^ 2 =
      (U + V) ^ 2 + (2 * α) • (Q * U) + (2 * α) • (Q * V) + α ^ 2 • (Q ^ 2) := by
    simp only [Algebra.smul_def, map_mul, map_ofNat, map_pow]
    ring
  change driftFiniteLogCoeffs _ _ _ = (_, _)
  simp only [W, μ, logCoeffs_polynomials, Prod.mk.injEq, he]
  dsimp only [M] at hQ hQQ hQU hQV
  simp only [map_add, LinearMap.map_smul, smul_eq_mul, hQ, hQQ, hQU, hQV]
  constructor <;> ring

end

end SigmaModel.DriftFiniteStabilityAux



