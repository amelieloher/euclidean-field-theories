module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.S7.RefChain.Chain
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.S7b.Mix.Reference

/-!
# The two-index Gaussian contraction

The tensor contraction at order two is matrix multiplication. Its left
and right covariance factors preserve the constant mode, so zero totals
are preserved (paper lines 2052–2053 and 2059).
-/

open Matrix

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}

/-- The two-index tensor contraction agrees with the matrix contraction. -/
public theorem stepA_contractJ_two (F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (x y : TorusSite N) :
    contractJ b m N ν t (fun xs => F (xs 0) (xs 1)) ![x, y] =
      ((refJ b m N ν t)ᵀ * F * refJ b m N ν t) x y := by
  let J := refJ b m N ν t
  change (∑ xs : Fin 2 → TorusSite (b * N), F (xs 0) (xs 1) * ∏ i, J (xs i) (![x, y] i)) =
    (Jᵀ * F * J) x y
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← (finTwoArrowEquiv (TorusSite (b * N))).symm.sum_comp (fun xs => F (xs 0) (xs 1) *
    (J (xs 0) x * J (xs 1) y)), Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  change F w z * (J w x * J z y) = J w x * F w z * J z y
  ring

private theorem stepA_const_of_conv {L : ℕ} [NeZero L]
    {F : Matrix (TorusSite L) (TorusSite L) ℝ} (hF : MatrixTranslationInvariant F) :
    F *ᵥ (fun _ => 1) = fun _ => matrixTotal F := by
  funext x
  simp only [Matrix.mulVec, dotProduct, mul_one, matrixTotal]
  calc
    _ = ∑ y, F x (y + x) := (Equiv.sum_comp (Equiv.addRight x) (F x)).symm
    _ = _ := Finset.sum_congr rfl fun y _ => by simpa only [zero_add] using hF x 0 y

private theorem stepA_refJ_const (hodd : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hT : matrixTotal (refCov b m (b * N) ν t)⁻¹ ≠ 0) :
    ∃ c : ℝ, refJ b m N ν t *ᵥ (fun _ => 1) = fun _ => c := by
  let C := refCov b m (b * N) ν t
  let D := refCov b (m + 1) N ν ((b : ℝ)^2 * t)
  let c := matrixTotal C⁻¹
  let d := matrixTotal D⁻¹
  have hC := ((referenceMatricesPosDef (b * N)).2 b m ν t hν ht).2
  have hc : C⁻¹ *ᵥ (fun _ => 1) = fun _ => c :=
    stepA_const_of_conv (mix_refPrecision_isConvolution b m ν t)
  have hd : D⁻¹ *ᵥ (fun _ => 1) = fun _ => d :=
    stepA_const_of_conv (mix_refPrecision_isConvolution b (m + 1) ν ((b : ℝ)^2 * t))
  have hC₁ : C *ᵥ (fun _ => 1) = fun _ => c⁻¹ := by
    have hh := congrArg (fun v => C *ᵥ v) hc
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'),
      Matrix.one_mulVec] at hh
    have he : (fun _ : TorusSite (b * N) => c) = c • fun _ => (1 : ℝ) := by ext; simp
    rw [he, Matrix.mulVec_smul] at hh
    calc
      _ = c⁻¹ • (c • (C *ᵥ fun _ => 1)) := by
        rw [smul_smul, inv_mul_cancel₀ (show c ≠ 0 from hT), one_smul]
      _ = _ := by rw [← hh]; funext x; simp
  have hB := blockAvg_transpose_const
    (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave) b N hodd
  have hJ := ((referenceChain_of referenceMatricesPosDef blockAvgMulTranspose) b hodd N m ν t hν ht).2.2
  refine ⟨d * ((b : ℝ)^3)⁻¹ * c⁻¹, ?_⟩
  rw [hJ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd]
  have hconst {L : ℕ} [NeZero L] (a : ℝ) : (fun _ : TorusSite L => a) = a • fun _ => (1 : ℝ) := by ext; simp
  rw [hconst d, Matrix.mulVec_smul, hB, hconst ((b : ℝ)^3)⁻¹, smul_smul, Matrix.mulVec_smul, hC₁]
  rfl

/-- The order-two contraction preserves zero total of a translation
invariant Hessian remainder. -/
public theorem stepA_contractJ_total (hodd : Odd b) (hν : 0 < ν) (ht : 0 < t)
    (hT : matrixTotal (refCov b m (b * N) ν t)⁻¹ ≠ 0)
    {F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ}
    (hF : MatrixTranslationInvariant F) (hF₀ : matrixTotal F = 0) :
    matrixTotal ((refJ b m N ν t)ᵀ * F * refJ b m N ν t) = 0 := by
  obtain ⟨c, hc⟩ := stepA_refJ_const hodd hν ht hT
  have hOne : F *ᵥ (fun _ => 1) = 0 := by rw [stepA_const_of_conv hF, hF₀]; rfl
  have h : ((refJ b m N ν t)ᵀ * F * refJ b m N ν t) *ᵥ (fun _ => 1) = 0 := by
    rw [← Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec]
    have he : (fun _ : TorusSite (b * N) => c) = c • fun _ => (1 : ℝ) := by ext; simp
    rw [he, Matrix.mulVec_smul, hOne, smul_zero, Matrix.mulVec_zero]
  simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, matrixTotal] using congrFun h 0

/-- Both row functionals of the input remainder vanish by the two
fitted mass and stiffness coordinates. -/
public theorem stepA_coordF2_zero {θ r g : ℝ} {H : TorusField (b * N) → ℝ}
    (h : IsCoords b m (b * N) θ t H ν r g)
    (hT : matrixTotal (refInvDerivT b m (b * N) ν t) ≠ 0) :
    matrixTotal (coordF2 b m (b * N) t H ν r) = 0 ∧
    secondMoment (coordF2 b m (b * N) t H ν r) = 0 := by
  have htot := h.2.2.2.2.2.1
  have hψ := h.2.2.2.2.1
  unfold coordPsi shapeDefect at hψ
  constructor
  · simp only [coordF2, matrixTotal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    change matrixTotal (coordB b m (b * N) t H ν) -
      ν * r * matrixTotal (refInvDerivT b m (b * N) ν t) = 0
    rw [htot, sub_self]
  · have hs : secondMoment (coordB b m (b * N) t H ν) -
        (ν * r) * secondMoment (refInvDerivT b m (b * N) ν t) = 0 := by
      rwa [← htot, mul_right_comm (ν * r), mul_div_cancel_right₀ _ hT] at hψ
    simpa only [coordF2, secondMoment, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, mul_left_comm (firstCoordSq _), ← Finset.mul_sum] using hs

end Phi44.Proofs
