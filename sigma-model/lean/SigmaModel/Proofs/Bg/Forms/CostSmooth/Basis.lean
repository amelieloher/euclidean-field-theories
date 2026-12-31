module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Invariance of the squared Hilbert-Schmidt norm under a change of orthonormal basis. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg.CostSmooth

/-- The sum of squared norms of a linear map on a finite orthonormal basis is intrinsic. -/
theorem sum_norm_sq_basis {I J E H : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : E →ₗ[ℝ] H) (b : OrthonormalBasis I ℝ E) (c : OrthonormalBasis J ℝ E) :
    (∑ i, ‖T (b i)‖ ^ 2) = ∑ j, ‖T (c j)‖ ^ 2 := by
  classical
  have h (x : E) : T x = ∑ j, ⟪c j, x⟫_ℝ • T (c j) := by
    nth_rw 1 [← c.sum_repr' x]
    rw [map_sum]
    simp only [map_smul]
  have he (i : I) : ‖T (b i)‖ ^ 2 =
      ∑ j, ∑ k, (⟪c j, b i⟫_ℝ * ⟪c k, b i⟫_ℝ) * ⟪T (c j), T (c k)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, h (b i), sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  have hb (k : J) : (∑ i, ⟪c j, b i⟫_ℝ * ⟪c k, b i⟫_ℝ) = ⟪c j, c k⟫_ℝ := by
    rw [← b.sum_inner_mul_inner (c j) (c k)]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (c k) (b i)]
  simp only [← Finset.sum_mul, hb]
  rw [Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, c.orthonormal.norm_eq_one]
    simp
  · intro k _ hk
    rw [c.orthonormal.inner_eq_zero (Ne.symm hk), zero_mul]
  · simp

/-- The squared coefficient sum of a bilinear map is invariant in each input basis. -/
theorem sum_norm_sq_bilinear {I J E H : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] H) (b : OrthonormalBasis I ℝ E) (c : OrthonormalBasis J ℝ E) :
    (∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2) = ∑ i, ∑ j, ‖B (c i) (c j)‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ‖B (b i) (c j)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => sum_norm_sq_basis (B (b i)) b c
    _ = ∑ j, ∑ i, ‖B (b i) (c j)‖ ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, ‖B (c i) (c j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => sum_norm_sq_basis (B.flip (c j)) b c
    _ = _ := Finset.sum_comm

end SigmaModel.Bg.CostSmooth
