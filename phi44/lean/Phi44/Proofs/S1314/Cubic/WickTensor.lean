module

public import Phi44.Proofs.S1314.Cubic.WickGenerator
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The finite Gaussian cubic resolvent on the kernel

At positive rate the sum of the three tensor precision operators is
invertible after adding the rate times the identity. Its action on the
Wick polynomial is the Gaussian generator identity at line 4796.
-/

open Matrix Finset
open scoped Matrix Kronecker ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

@[expose] public noncomputable def cubicWickTensor (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (φ : X → ℝ) : ℝ :=
  ∑ ijk, K ijk * wickProduct C 3 ![ijk.1, ijk.2.1, ijk.2.2] φ

@[expose] public noncomputable def cubicTensorMatrix (A : Matrix X X ℝ) (u : ℝ) :
    Matrix (X × X × X) (X × X × X) ℝ :=
  u • 1 + A ⊗ₖ (1 ⊗ₖ 1) + 1 ⊗ₖ (A ⊗ₖ 1) + 1 ⊗ₖ (1 ⊗ₖ A)

omit [Fintype X] [DecidableEq X] in
public theorem cubic_wick_three (C : Matrix X X ℝ) (i j k : X) (φ : X → ℝ) :
    wickProduct C 3 ![i, j, k] φ =
      φ i * φ j * φ k - C i j * φ k - C i k * φ j - C j k * φ i := by
  change φ i * wickProduct (fun x y => C x y) 2 ![j, k] φ -
      (∑ l : Fin 2, C i (![j, k] l) * φ (Fin.removeNth l ![j, k] 0)) = _
  rw [wickProduct_two, Fin.sum_univ_two]
  change φ i * (φ j * φ k - C j k) - (C i j * φ k + C i k * φ j) = _
  ring

public theorem cubic_tensorMatrix_posDef {A : Matrix X X ℝ} (hA : A.PosSemidef) {u : ℝ} (hu : 0 < u) :
    (cubicTensorMatrix A u).PosDef :=
  (((Matrix.PosDef.one.smul hu).add_posSemidef
    (hA.kronecker (Matrix.PosSemidef.one.kronecker Matrix.PosSemidef.one))).add_posSemidef
    (Matrix.PosSemidef.one.kronecker (hA.kronecker Matrix.PosSemidef.one))).add_posSemidef
    (Matrix.PosSemidef.one.kronecker (Matrix.PosSemidef.one.kronecker hA))

public theorem cubic_tensorMatrix_mulVec (A : Matrix X X ℝ) (u : ℝ)
    (K : X × X × X → ℝ) (i j k : X) :
    (cubicTensorMatrix A u *ᵥ K) (i, j, k) =
      u * K (i, j, k) + (∑ x, A i x * K (x, j, k)) +
        (∑ x, A j x * K (i, x, k)) + (∑ x, A k x * K (i, j, x)) := by
  unfold cubicTensorMatrix
  rw [add_mulVec, add_mulVec, add_mulVec, smul_mulVec, one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]

public theorem cubic_tensor_resolvent_mulVec {A : Matrix X X ℝ} (hA : A.PosSemidef)
    {u : ℝ} (hu : 0 < u) (K₀ : X × X × X → ℝ) :
    cubicTensorMatrix A u *ᵥ ((cubicTensorMatrix A u)⁻¹ *ᵥ K₀) = K₀ := by
  have hd := (cubic_tensorMatrix_posDef hA hu).isUnit
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hd), one_mulVec]

omit [DecidableEq X] in
private theorem cubic_wick_contDiff (C : Matrix X X ℝ) (i j k : X) :
    ContDiff ℝ ∞ (wickProduct (fun x y => C x y) 3 ![i, j, k]) := by
  have he : wickProduct (fun x y => C x y) 3 ![i, j, k] =
      fun φ => φ i * φ j * φ k - C i j * φ k - C i k * φ j - C j k * φ i :=
    funext (cubic_wick_three C i j k)
  rw [he]
  fun_prop

omit [DecidableEq X] in
public theorem cubic_wickTensor_contDiff (C : Matrix X X ℝ) (K : X × X × X → ℝ) :
    ContDiff ℝ ∞ (cubicWickTensor C K) := by
  unfold cubicWickTensor
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (cubic_wick_contDiff C i.1 i.2.1 i.2.2)

private theorem cubic_sitePartial_sum {I : Type} (s : Finset I) (f : I → (X → ℝ) → ℝ)
    (h : ∀ i ∈ s, Differentiable ℝ (f i)) (x : X) (φ : X → ℝ) :
    sitePartial x (fun ψ => ∑ i ∈ s, f i ψ) φ = ∑ i ∈ s, sitePartial x (f i) φ := by
  have hd : HasFDerivAt (fun ψ => ∑ i ∈ s, f i ψ) (∑ i ∈ s, fderiv ℝ (f i) φ) φ :=
    HasFDerivAt.fun_sum fun i hi => (h i hi φ).hasFDerivAt
  unfold sitePartial
  rw [hd.fderiv, _root_.sum_apply]

private theorem cubic_sitePartial_mul_const (f : (X → ℝ) → ℝ)
    {φ : X → ℝ} (hf : DifferentiableAt ℝ f φ) (c : ℝ) (x : X) :
    sitePartial x (fun ψ => c * f ψ) φ = c * sitePartial x f φ := by
  unfold sitePartial
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  rfl

private theorem cubic_wick_partial_differentiable (C : Matrix X X ℝ) (i j k x : X) :
    Differentiable ℝ (sitePartial x (wickProduct C 3 ![i, j, k])) := by
  let W := wickProduct (fun x y => C x y) 3 ![i, j, k]
  have hw : ContDiff ℝ ∞ W := cubic_wick_contDiff C i j k
  have hd : ContDiff ℝ 1 (fun φ => fderiv ℝ W φ (Pi.single x 1)) :=
    (hw.fderiv_right (by simp)).clm_apply contDiff_const
  exact hd.differentiable_one

private theorem cubic_wickTensor_partial (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (x : X) (φ : X → ℝ) :
    sitePartial x (cubicWickTensor C K) φ =
      ∑ ijk, K ijk * sitePartial x (wickProduct C 3 ![ijk.1, ijk.2.1, ijk.2.2]) φ := by
  unfold cubicWickTensor
  rw [cubic_sitePartial_sum]
  · exact sum_congr rfl fun ijk _ => cubic_sitePartial_mul_const _
      ((cubic_wick_contDiff C ijk.1 ijk.2.1 ijk.2.2).differentiable (by simp) φ) _ _
  · intro ijk _
    exact (cubic_wick_contDiff C ijk.1 ijk.2.1 ijk.2.2).differentiable (by simp) |>.const_mul _

private theorem cubic_wickTensor_second (C : Matrix X X ℝ) (K : X × X × X → ℝ)
    (x : X) (φ : X → ℝ) :
    sitePartial x (sitePartial x (cubicWickTensor C K)) φ =
      ∑ ijk, K ijk * sitePartial x (sitePartial x (wickProduct C 3 ![ijk.1, ijk.2.1, ijk.2.2])) φ := by
  rw [funext (cubic_wickTensor_partial C K x), cubic_sitePartial_sum]
  · exact sum_congr rfl fun ijk _ => cubic_sitePartial_mul_const _
      (cubic_wick_partial_differentiable C ijk.1 ijk.2.1 ijk.2.2 x φ) _ _
  · intro ijk _
    exact (cubic_wick_partial_differentiable C ijk.1 ijk.2.1 ijk.2.2 x).const_mul _

/-- The nonnegative Gaussian generator plus the rate acts on a cubic
Wick polynomial by the three-index matrix applied to its kernel. -/
public theorem cubic_wickTensor_generator (C A : Matrix X X ℝ) (K : X × X × X → ℝ)
    (hC : C.IsSymm) (hAC : A * C = 1) {u : ℝ} (hu : 0 < u) (hA : A.PosSemidef)
    (φ : X → ℝ) :
    (∑ x, ((A *ᵥ φ) x * sitePartial x (cubicWickTensor C K) φ -
      sitePartial x (sitePartial x (cubicWickTensor C K)) φ)) + u * cubicWickTensor C K φ =
      cubicWickTensor C (cubicTensorMatrix A u *ᵥ K) φ := by
  let W (ijk : X × X × X) := wickProduct (fun x y => C x y) 3 ![ijk.1, ijk.2.1, ijk.2.2]
  let J := cubicTensorMatrix A u
  have hJ : Jᵀ = J := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (cubic_tensorMatrix_posDef hA hu).isHermitian.eq
  have hs₀ : (∑ x, ((A *ᵥ φ) x * sitePartial x (cubicWickTensor C K) φ -
      sitePartial x (sitePartial x (cubicWickTensor C K)) φ)) =
    ∑ ijk, K ijk * ∑ x, ((A *ᵥ φ) x * sitePartial x (W ijk) φ -
      sitePartial x (sitePartial x (W ijk)) φ) := by
    simp only [cubic_wickTensor_partial, cubic_wickTensor_second, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun ijk _ => sum_congr rfl fun x _ => ?_
    dsimp [W]
    ring
  have hs (ijk : X × X × X) :
      (∑ x, ((A *ᵥ φ) x * sitePartial x (W ijk) φ -
        sitePartial x (sitePartial x (W ijk)) φ)) + u * W ijk φ =
      (J *ᵥ (fun l => W l φ)) ijk := by
    rcases ijk with ⟨i, j, k⟩
    rw [cubic_tensorMatrix_mulVec]
    have he := cubic_gaussian_wick_generator A C hC hAC i j k φ
    change (∑ x, ((A *ᵥ φ) x * sitePartial x (W (i, j, k)) φ -
      sitePartial x (sitePartial x (W (i, j, k))) φ)) =
      (∑ x, A i x * W (x, j, k) φ) + (∑ x, A j x * W (i, x, k) φ) +
      (∑ x, A k x * W (i, j, x) φ) at he
    rw [he]
    ring
  calc
    _ = ∑ ijk, K ijk * ((∑ x, ((A *ᵥ φ) x * sitePartial x (W ijk) φ -
        sitePartial x (sitePartial x (W ijk)) φ)) + u * W ijk φ) := by
      rw [hs₀]
      change (∑ ijk, K ijk * _) + u * (∑ ijk, K ijk * W ijk φ) = _
      simp only [mul_add, sum_add_distrib, Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun ijk _ => by ring
    _ = K ⬝ᵥ J *ᵥ (fun l => W l φ) := by simp only [hs, dotProduct]
    _ = (fun l => W l φ) ⬝ᵥ J *ᵥ K := by
      nth_rw 1 [← hJ]
      exact dotProduct_transpose_mulVec J K _
    _ = _ := dotProduct_comm _ _

end Phi44.Proofs
