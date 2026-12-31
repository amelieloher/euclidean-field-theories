module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.S1314.TwoGrad.BlockEnergy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# Replacing smoothed block profiles by block indicators

The difference in Step 3 has squared operator norm at most
the Gram deficit of the smoothed block matrix.
-/

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

private theorem compression_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (U : Matrix Y X ℝ) {A B : Matrix X X ℝ} (h : A ≤ B) :
    U * A * Uᵀ ≤ U * B * Uᵀ := by
  rw [Matrix.le_iff] at h ⊢
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same U

/-- Smoothing a normalized family of block indicators causes a
squared error bounded by the deficit of its row Gram matrix. -/
public theorem smoothing_defect_gram_le {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (S : Matrix X X ℝ) (U : Matrix Y X ℝ)
    (hS : 0 ≤ S) (hS₁ : S ≤ 1) (hU : U * Uᵀ = 1) :
    (U - U * S) * (U - U * S)ᵀ ≤ 1 - (U * S) * (U * S)ᵀ := by
  have hSt : Sᵀ = S := isHermitian_iff_isSymm.mp hS.posSemidef.isHermitian
  have hc : Commute S (1 - S) := (Commute.one_right S).sub_right (Commute.refl S)
  have hn := Commute.mul_nonneg hS (sub_nonneg.mpr hS₁) hc
  have h₂ : (1 - S) * (1 - S) ≤ 1 - S * S := by
    apply sub_nonneg.mp
    have hh : 0 ≤ S * (1 - S) + S * (1 - S) := add_nonneg hn hn
    convert hh using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  convert compression_le U h₂ using 1
  · have he : U - U * S = U * (1 - S) := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [he, transpose_mul, transpose_sub, transpose_one, hSt]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hU, transpose_mul, hSt]
    simp only [Matrix.mul_assoc]

/-- At the smoothing in the pinned paper, replacing the normalized
spin block sum by its unsmoothed block indicator has squared
operator norm at most (2ℓ)⁻¹. -/
public theorem block_smoothing_defect_sq_le {k N : ℕ} [NeZero N] (hN : 1 < N)
    (r : ℕ) (hr : k = 2 * r) :
    let U := (((k + 1 : ℕ) : ℝ)) • blockAvg (k + 1) N
    let B := U * smoothing ((k + 1) * N)
    ‖(U - B)ᵀ‖ ^ 2 ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
  intro U B
  let L := (k + 1) * N
  let S := smoothing L
  let a := 1 / (2 * ((k + 1 : ℕ) : ℝ))
  have hs : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hS : 0 ≤ S := (referenceMatricesPosDef L).1.posSemidef.nonneg
  have hS₁ : S ≤ 1 := by
    apply sub_nonneg.mp
    have hh : 1 - S = (64 : ℝ)⁻¹ • (-laplacian L) := by
      dsimp only [S]
      rw [smoothing, sub_add_cancel_left, smul_neg]
    rw [hh, Matrix.nonneg_iff_posSemidef]
    have hLap : (-laplacian L).PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      · have he := (referenceMatricesPosDef L).1.isHermitian
        rw [smoothing] at he
        have h₁ := he.sub (Matrix.isHermitian_one : (1 : Matrix (TorusSite L) (TorusSite L) ℝ).IsHermitian)
        rw [add_sub_cancel_left] at h₁
        have h := h₁.smul (IsSelfAdjoint.all (-64 : ℝ))
        simpa only [smul_smul, show (-64 : ℝ) * (64 : ℝ)⁻¹ = -1 by norm_num, neg_one_smul] using h
      · intro f
        rw [star_trivial, torusEnergy]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hLap.smul (by norm_num)
  have hU : U * Uᵀ = 1 := by
    have ho : Odd (k + 1) := ⟨r, by omega⟩
    simp only [U, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      blockAvgMulTranspose _ ho _]
    rw [show ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) = 1
      by field_simp, one_smul]
  let K := U - B
  have hK : 0 ≤ K * Kᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (Matrix.posSemidef_self_mul_conjTranspose K).nonneg
  have hK' : K * Kᵀ ≤ algebraMap ℝ (Matrix (TorusSite N) (TorusSite N) ℝ) a :=
    (smoothing_defect_gram_le S U hS hS₁ hU).trans (block_gram_order_le hN r hr).2
  have hN' := norm_of_positive_le (K * Kᵀ) a (by dsimp only [a]; positivity) hK hK'
  have he := l2_opNorm_conjTranspose_mul_self Kᵀ
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, ← pow_two] at he
  rw [he] at hN'
  exact hN'

end Phi44.Proofs.TwoGrad
