module

public import SigmaModel.Statements.Entropy.Harmonic
public import SigmaModel.Proofs.Bg.Sphere.Moments.Radial
public import SigmaModel.Proofs.Bg.Sphere.Moments.Signs
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import SigmaModel.Proofs.Entropy.Harmonic.PolynomialRays

/-! # Spherical harmonic orthogonality (P2:L5389–5393).
Gaussian integration by parts (L2513, L2571) and the radial decomposition (L7811)
give the orthogonality of distinct eigenspaces of the homogeneous degree operator.
-/

public section

open MeasureTheory MvPolynomial Finset SigmaModel.Bg
open scoped MatrixOrder

namespace SigmaModel.EntropyHarmonic

private noncomputable def gaussianMean {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun P := ∫ x, eval x P ∂gaussianCoords 0 (1 : Matrix ι ι ℝ)
  map_add' P Q := by
    simp only [eval_add]
    exact integral_add (Bg.WickStep.integrableEval _ P) (Bg.WickStep.integrableEval _ Q)
  map_smul' c P := by
    simp only [smul_eval, integral_const_mul, RingHom.id_apply, smul_eq_mul]

private theorem gaussianMean_ibp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (P : MvPolynomial ι ℝ) :
    gaussianMean (X i * P) = gaussianMean (pderiv i P) := by
  have h := (Bg.WickStep.proof (1 : Matrix ι ι ℝ) i P Matrix.PosSemidef.one).2
  simpa [gaussianMean, Matrix.one_apply] using h

private theorem gaussianMean_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : MvPolynomial ι ℝ} {m : ℕ} (hP : P.IsHomogeneous m)
    (hΔ : (∑ i, pderiv i (pderiv i P)) = 0) (Q : MvPolynomial ι ℝ) :
    (m : ℝ) * gaussianMean (P * Q) =
      ∑ i, gaussianMean (pderiv i P * pderiv i Q) := by
  have h := congrArg (fun R => gaussianMean (R * Q)) hP.sum_X_mul_pderiv
  rw [smul_mul_assoc m P Q] at h
  rw [map_nsmul] at h
  simp only [Finset.sum_mul, map_sum, nsmul_eq_mul] at h
  rw [← h]
  simp_rw [mul_assoc, gaussianMean_ibp, pderiv_mul, map_add]
  rw [sum_add_distrib, ← map_sum, ← Finset.sum_mul, hΔ, zero_mul, map_zero, zero_add]

private theorem gaussianMean_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : MvPolynomial ι ℝ} {m k : ℕ} (hmk : m ≠ k)
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous k)
    (hΔP : (∑ i, pderiv i (pderiv i P)) = 0)
    (hΔQ : (∑ i, pderiv i (pderiv i Q)) = 0) :
    gaussianMean (P * Q) = 0 := by
  have h₁ := gaussianMean_energy hP hΔP Q
  have h₂ := gaussianMean_energy hQ hΔQ P
  simp_rw [mul_comm (pderiv _ Q), mul_comm Q P] at h₂
  apply (mul_eq_zero.mp (show ((m : ℝ) - k) * gaussianMean (P * Q) = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr (by exact_mod_cast hmk)

end SigmaModel.EntropyHarmonic

namespace SigmaModel

theorem EntropyHarmonicOrthogonality.proof : EntropyHarmonicOrthogonality.Stmt := by
  intro n m k hn hmk P Q hP hQ hΔP hΔQ
  let R := P * Q
  have hR : R.IsHomogeneous (m + k) := hP.mul hQ
  simp_rw [← eval_mul]
  change (∫ q : Sph n, eval (fun i => (q : Amb n) i) R ∂sphUnif n) = 0
  by_cases he : Even (m + k)
  · obtain ⟨j, hj⟩ := he
    have hdeg : m + k = 2 * j := by omega
    have h := Bg.SphereMomentProof.integral_even_homogeneous (by omega : 0 < n) j
      (fun x : Amb n => eval (fun i => x i) R) (fun r q _ => by
        rw [← hdeg]
        exact EntropyHarmonic.eval_scale hR r (fun i => (q : Amb n) i))
    have hzero := EntropyHarmonic.gaussianMean_orthogonal hmk hP hQ hΔP hΔQ
    change (∫ x, eval x R ∂Bg.gaussianCoords 0 (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 at hzero
    rw [hzero, smul_eq_mul] at h
    have hd : 0 < Bg.sphereMomentDenom n j := by
      unfold Bg.sphereMomentDenom
      exact Finset.prod_pos fun i _ => by positivity
    exact (mul_eq_zero.mp h.symm).resolve_left hd.ne'
  · have ho : Odd (m + k) := (Nat.even_or_odd _).resolve_left he
    apply Bg.SphereMomentProof.integral_eq_zero_of_rotation (LinearIsometryEquiv.neg ℝ)
    intro q
    change eval (fun i => -(q : Amb n) i) R = -eval (fun i => (q : Amb n) i) R
    simpa [ho.neg_one_pow] using
      EntropyHarmonic.eval_scale hR (-1) (fun i => (q : Amb n) i)

end SigmaModel
