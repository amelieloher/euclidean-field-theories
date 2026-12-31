module

public import SigmaModel.Proofs.Spin.Source.GaussianRows

/-!
# Gaussian contraction of quadratic coefficients
L3496–L3498. The mean of any bilinear expression in a Gaussian field
is the expression at the mean plus the covariance contracted with
its coefficient matrix.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- The affine second moment contains the product of means and the covariance entry. -/
theorem gaussian_coordinate_affine_second {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : P.PosSemidef) (m : I → ℝ) (i j : I) :
    Integrable (fun z => z i * z j) (gaussianCoords m P) ∧
      (∫ z, z i * z j ∂gaussianCoords m P) = m i * m j + P i j := by
  have hprod : Integrable (fun z => z i * z j) (gaussianCoords m P) :=
    Homotopy.gaussian_integrable_of_growth (by fun_prop) m P
      (C := 1) (k := 2) fun z => by
        rw [norm_mul, one_mul, pow_two]
        exact mul_le_mul ((norm_le_pi_norm z i).trans (by linarith [norm_nonneg z]))
          ((norm_le_pi_norm z j).trans (by linarith [norm_nonneg z])) (norm_nonneg _)
          (by positivity)
  refine ⟨hprod, ?_⟩
  rw [← Homotopy.gaussian_coords_translate m P,
    integral_map (by fun_prop) (by fun_prop)]
  change (∫ z, (m i + z i) * (m j + z j) ∂gaussianCoords 0 P) = _
  have hc (k : I) : Integrable (fun z => z k) (gaussianCoords 0 P) :=
    Homotopy.gaussian_integrable_of_growth (continuous_apply k) 0 P
      (C := 1) (k := 1) fun z => by
        simp only [one_mul, pow_one]
        exact (norm_le_pi_norm z k).trans (by linarith [norm_nonneg z])
  have hi := (hc i).mul_const (m j)
  have hj := (hc j).const_mul (m i)
  have hp := (gaussian_coordinate_second P hP i j).1
  have hconst : Integrable (fun _ : I → ℝ => m i * m j) (gaussianCoords 0 P) :=
    integrable_const _
  simp_rw [add_mul, mul_add]
  have hL : Integrable (fun z => m i * m j + m i * z j) (gaussianCoords 0 P) :=
    hconst.add hj
  have hR : Integrable (fun z => z i * m j + z i * z j) (gaussianCoords 0 P) := hi.add hp
  rw [integral_add hL hR, integral_add hconst hj, integral_add hi hp]
  have hz₁ : (∫ z, m i * z j ∂gaussianCoords 0 P) = 0 := by
    rw [integral_const_mul, Homotopy.integral_centered_coordinate, mul_zero]
  have hz₂ : (∫ z, z i * m j ∂gaussianCoords 0 P) = 0 := by
    rw [integral_mul_const, Homotopy.integral_centered_coordinate, zero_mul]
  rw [hz₁, hz₂, (gaussian_coordinate_second P hP i j).2]
  simp

/-- Coordinate expansion of a continuous bilinear map on a finite coordinate product. -/
theorem bilinear_coordinate_expansion {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] E) (z w : I → ℝ) :
    D z w = ∑ i, ∑ j, (z i * w j) • D (Pi.single i 1) (Pi.single j 1) := by
  have hz : z = ∑ i, z i • (Pi.single i 1 : I → ℝ) := by
    funext i
    simp [Pi.single_apply]
  have hw : w = ∑ j, w j • (Pi.single j 1 : I → ℝ) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [hz, hw]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, sum_apply, smul_apply]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (w _)]

/-- Expected quadratic form, with an arbitrary finite-dimensional range and singular
covariances permitted. -/
theorem gaussian_bilinear_mean {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Matrix I I ℝ) (hP : P.PosSemidef) (m : I → ℝ)
    (D : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] E) :
    (∫ z, D z z ∂gaussianCoords m P) = D m m +
      ∑ i, ∑ j, P i j • D (Pi.single i 1) (Pi.single j 1) := by
  let Eij := fun i j => D (Pi.single i 1) (Pi.single j 1)
  have h (i j : I) : Integrable (fun z => (z i * z j) • Eij i j) (gaussianCoords m P) :=
    (gaussian_coordinate_affine_second P hP m i j).1.smul_const _
  have he (z : I → ℝ) : D z z = ∑ i, ∑ j, (z i * z j) • Eij i j :=
    bilinear_coordinate_expansion D z z
  rw [bilinear_coordinate_expansion D m m]
  rw [show (fun z : I → ℝ => D z z) =
      (fun z => ∑ i, ∑ j, (z i * z j) • Eij i j) from funext he]
  change (∫ z, ∑ i, ∑ j, (z i * z j) • Eij i j ∂gaussianCoords m P) =
    (∑ i, ∑ j, (m i * m j) • Eij i j) + ∑ i, ∑ j, P i j • Eij i j
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  have hi (i : I) :
      (∫ z, ∑ j, (z i * z j) • Eij i j ∂gaussianCoords m P) =
        ∑ j, (m i * m j + P i j) • Eij i j := by
    rw [integral_finsetSum _ (fun j _ => h i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul_const, (gaussian_coordinate_affine_second P hP m i j).2]
  simp_rw [hi, add_smul, Finset.sum_add_distrib]

end SigmaModel.SpinSource
