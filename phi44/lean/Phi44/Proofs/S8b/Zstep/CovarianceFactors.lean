module

public import Mathlib.Analysis.Matrix.Order
import Phi44.Proofs.S8b.Zstep.RelativeCovariance
import Mathlib.Tactic.NoncommRing

/-! # Common covariance factors for a Gaussian stiffness coupling (paper line 2241) -/

open Matrix
open scoped MatrixOrder Matrix

namespace Phi44.Proofs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem zstep_sqrt_below_one {R : Matrix ι ι ℝ} (hR : 0 ≤ R) (hR₁ : R ≤ 1) :
    CFC.sqrt R ≤ 1 := by
  let P := CFC.sqrt R
  have hP : P.PosSemidef := (CFC.sqrt_nonneg R).posSemidef
  have hPP : P * P = R := CFC.sqrt_mul_sqrt_self R hR
  have hI : ((1 : Matrix ι ι ℝ) + P).PosDef :=
    Matrix.PosDef.add_posSemidef Matrix.PosDef.one hP
  let : Invertible ((1 : Matrix ι ι ℝ) + P) := hI.isUnit.invertible
  have hcomm : Commute (1 - R) (1 + P) := by
    show (1 - R) * (1 + P) = (1 + P) * (1 - R)
    rw [← hPP]
    noncomm_ring
  have hcomm' := hcomm.invOf_right
  rw [Matrix.invOf_eq_nonsing_inv] at hcomm'
  have h := hcomm'.mul_nonneg (Matrix.le_iff.mp hR₁).nonneg hI.inv.posSemidef.nonneg
  have he : (1 - R) * (1 + P)⁻¹ = 1 - P := by
    rw [← hPP, show 1 - P * P = (1 - P) * (1 + P) by noncomm_ring, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hI.isUnit), Matrix.mul_one]
  rw [he] at h
  exact Matrix.le_iff.mpr h.posSemidef

private theorem zstep_sqrt_above_covariance {R : Matrix ι ι ℝ} (hR : 0 ≤ R) (hR₁ : R ≤ 1) :
    R ≤ CFC.sqrt R := by
  let P := CFC.sqrt R
  have hcomm : Commute P (1 - P) := (Commute.one_right P).sub_right (Commute.refl P)
  have he : P * (1 - P) = P - R := by
    rw [mul_sub, mul_one, CFC.sqrt_mul_sqrt_self R hR]
  have h := hcomm.mul_nonneg (CFC.sqrt_nonneg R)
    (Matrix.le_iff.mp (zstep_sqrt_below_one hR hR₁)).nonneg
  rw [he] at h
  exact Matrix.le_iff.mpr h.posSemidef

private theorem zstep_square_le_scalar {D : Matrix ι ι ℝ} (hD : 0 ≤ D) {d : ℝ} (hd : 0 ≤ d)
    (hD₁ : D ≤ d • (1 : Matrix ι ι ℝ)) :
    D * D ≤ d ^ 2 • (1 : Matrix ι ι ℝ) := by
  let U : Matrix ι ι ℝ := d • 1
  have hcomm : Commute U D := by
    show (d • (1 : Matrix ι ι ℝ)) * D = D * (d • (1 : Matrix ι ι ℝ))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hcomm' : Commute (U - D) (U + D) :=
    ((Commute.refl U).add_right hcomm).sub_left (hcomm.symm.add_right (Commute.refl D))
  have hs : 0 ≤ U + D := add_nonneg (Matrix.PosSemidef.one.smul hd).nonneg hD
  have h := hcomm'.mul_nonneg (Matrix.le_iff.mp hD₁).nonneg hs
  have he : (U - D) * (U + D) = U * U - D * D := by noncomm_ring [hcomm.eq]
  have hu : U * U = d ^ 2 • (1 : Matrix ι ι ℝ) := by
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, sq]
  rw [he, hu] at h
  exact Matrix.le_iff.mpr h.posSemidef

/-- Two relatively close covariances admit factors on the same standard
Gaussian space whose squared difference is quadratically small in the
relative change. The factors need not commute. -/
public theorem zstep_covariance_factors {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {q : ℝ} (hq : 1 ≤ q) (hl : q⁻¹ • A ≤ B) (hu : B ≤ A) :
    ∃ S T : Matrix ι ι ℝ, S * Sᵀ = A ∧ T * Tᵀ = B ∧
      (T - S) * (T - S)ᵀ ≤ (q - 1) ^ 2 • A := by
  let S := CFC.sqrt A
  have hS : S.PosDef :=
    (CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr
      ((CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit)
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hST : Sᵀ = S := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSiT : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hSi : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hSi' : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  let R := S⁻¹ * B * S⁻¹
  have hR : 0 ≤ R := by
    have hh := hB.posSemidef.mul_mul_conjTranspose_same S⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hSiT, ← Matrix.nonneg_iff_posSemidef] at hh
  have hSA : S⁻¹ * A * S⁻¹ = 1 := by
    rw [← hSS, ← Matrix.mul_assoc, hSi', Matrix.one_mul, hSi]
  have hR₁ : R ≤ 1 := by
    have hh := zstep_push_cov_order S⁻¹ hu
    rwa [hSiT, hSA] at hh
  have hRl : q⁻¹ • (1 : Matrix ι ι ℝ) ≤ R := by
    have hh := zstep_push_cov_order S⁻¹ hl
    rwa [hSiT, Matrix.mul_smul, Matrix.smul_mul, hSA] at hh
  let P := CFC.sqrt R
  let D := 1 - P
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hD : 0 ≤ D := (Matrix.le_iff.mp (zstep_sqrt_below_one hR hR₁)).nonneg
  have hDP : q⁻¹ • (1 : Matrix ι ι ℝ) ≤ P := hRl.trans (zstep_sqrt_above_covariance hR hR₁)
  have hD₁ : D ≤ (q - 1) • (1 : Matrix ι ι ℝ) := by
    apply Matrix.le_iff.mpr
    have hs : 0 ≤ q - 2 + q⁻¹ := by
      have hh := sq_nonneg (q - 1)
      have hqx : q * q⁻¹ = 1 := mul_inv_cancel₀ hq₀.ne'
      apply (le_of_mul_le_mul_right ?_ hq₀)
      nlinarith only [hh, hqx]
    have he : (q - 1) • (1 : Matrix ι ι ℝ) - D =
        (q - 2 + q⁻¹) • (1 : Matrix ι ι ℝ) + (P - q⁻¹ • 1) := by
      dsimp [D]
      rw [← one_smul ℝ (1 : Matrix ι ι ℝ)]
      module
    rw [he]
    exact (Matrix.PosSemidef.one.smul hs).add (Matrix.le_iff.mp hDP)
  have hPP : P * P = R := CFC.sqrt_mul_sqrt_self R hR
  have hPT : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg R).posSemidef.isHermitian.eq
  refine ⟨S, S * P, by rw [hST, hSS], ?_, ?_⟩
  · rw [Matrix.transpose_mul, hST, hPT, Matrix.mul_assoc S P (P * S), ← Matrix.mul_assoc P P S, hPP]
    dsimp [R]
    rw [Matrix.mul_assoc, hSi' , Matrix.mul_one, ← Matrix.mul_assoc,
      hSi, Matrix.one_mul]
  · have hh := zstep_push_cov_order S (zstep_square_le_scalar hD (sub_nonneg.mpr hq) hD₁)
    rw [hST, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hSS] at hh
    convert hh using 1
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hST, hPT]
    dsimp [D]
    noncomm_ring

end Phi44.Proofs
