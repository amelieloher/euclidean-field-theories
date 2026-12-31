module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Basis-independent bilinear trace
L3496–L3498. The trace of the vector-valued Hessian is independent
of the chosen orthonormal coordinate frame.
-/

public section

namespace SigmaModel.SpinSource

open scoped RealInnerProductSpace

private theorem bilinear_basis_expansion {E F I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
    (D : E →L[ℝ] E →L[ℝ] F) (B : OrthonormalBasis I ℝ E) (x y : E) :
    D x y = ∑ i, ∑ j, (B.repr x i * B.repr y j) • D (B i) (B j) := by
  conv_lhs => rw [← B.sum_repr x, ← B.sum_repr y]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (B.repr y _)]

/-- Trace of a continuous vector-valued bilinear map in an orthonormal frame. -/
theorem bilinear_trace_basis {E F I J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [Fintype J]
    (D : E →L[ℝ] E →L[ℝ] F)
    (B : OrthonormalBasis I ℝ E) (C : OrthonormalBasis J ℝ E) :
    (∑ i, D (B i) (B i)) = ∑ j, D (C j) (C j) := by
  classical
  have hr (j k : J) : (∑ i, C.repr (B i) j * C.repr (B i) k) =
      if j = k then 1 else 0 := by
    simp only [OrthonormalBasis.repr_apply_apply]
    calc
      _ = ∑ i, inner ℝ (C j) (B i) * inner ℝ (B i) (C k) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (C k) (B i)]
      _ = _ := by rw [B.sum_inner_mul_inner]; exact C.inner_eq_ite j k
  have he (i : I) : D (B i) (B i) =
      ∑ j, ∑ k, (C.repr (B i) j * C.repr (B i) k) • D (C j) (C k) :=
    bilinear_basis_expansion D C _ _
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hr, ite_smul, one_smul, zero_smul]
  simp

end SigmaModel.SpinSource
