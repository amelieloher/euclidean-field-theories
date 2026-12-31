module

public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed

/-!
# TreePoly: the Frobenius norm of the matrices of `SU(N)` and `𝔰𝔲(N)`

`|V| = ‖V - 1‖_F / √N` for `V ∈ SU(N)`, `|X| = ‖X‖_F / √N` for `X ∈ 𝔰𝔲(N)`, and `exp(-X) = exp(X)⁻¹`.
-/

public section

open Matrix

namespace YMFlow.M1.TreePoly

variable {N : ℕ}

section Frob

open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm is the real part of `tr(Mᴴ M)`. -/
theorem frob_sq (M : Matrix (Fin N) (Fin N) ℂ) : ‖M‖ ^ 2 = (Mᴴ * M).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)]
  norm_num
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show star (M j i) * M j i = (Complex.normSq (M j i) : ℂ) from
    Complex.normSq_eq_conj_mul_self.symm, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem star_mul_self' (V : SU N) : star (V : Matrix (Fin N) (Fin N) ℂ) * V = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1)

/-- `‖V - 1‖² = 2N - 2 Re tr V`. -/
theorem frob_sq_sub_one (V : SU N) :
    ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ ^ 2 = 2 * N - 2 * (V : Matrix (Fin N) (Fin N) ℂ).trace.re := by
  rw [frob_sq]
  have h : ((V : Matrix (Fin N) (Fin N) ℂ) - 1)ᴴ * ((V : Matrix (Fin N) (Fin N) ℂ) - 1) =
      2 • (1 : Matrix (Fin N) (Fin N) ℂ) - ((V : Matrix (Fin N) (Fin N) ℂ) + (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
    have := star_mul_self' V
    rw [Matrix.star_eq_conjTranspose] at this
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, this]
    rw [two_smul]
    abel
  rw [h, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_conjTranspose]
  simp [Complex.sub_re, Complex.add_re]
  ring

/-- `|V| = ‖V - 1‖ / √N`. -/
theorem absSU_eq (hN : 0 < N) (V : SU N) :
    absSU V = ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ / Real.sqrt N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 2 * rho V = ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ ^ 2 / N := by
    rw [frob_sq_sub_one, rho]
    field_simp
  rw [absSU, h2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem lie_norm_sq (A : Lie N) : ‖A‖ ^ 2 = -(A.mat * A.mat).trace.re / N := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

theorem lie_norm_sq_frob (A : Lie N) : ‖A‖ ^ 2 = ‖A.mat‖ ^ 2 / N := by
  rw [lie_norm_sq, frob_sq]
  have hs : star A.mat = -A.mat := (A : ↥(lieSub N)).2.1
  rw [Matrix.star_eq_conjTranspose] at hs
  rw [hs, Matrix.neg_mul, Matrix.trace_neg]
  simp

/-- `‖X‖_F = √N |X|` on the Lie algebra. -/
theorem frob_lie (hN : 0 < N) (A : Lie N) : ‖A.mat‖ = Real.sqrt N * ‖A‖ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := lie_norm_sq_frob A
  have h2 : ‖A.mat‖ ^ 2 = (Real.sqrt N * ‖A‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hN'.le, h]
    field_simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h2

theorem lie_mat_add (A B : Lie N) : (A + B).mat = A.mat + B.mat := rfl

theorem lie_mat_neg (A : Lie N) : (-A).mat = -A.mat := rfl

theorem lie_mat_sum (l : List (Lie N)) : l.sum.mat = (l.map Lie.mat).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.sum_cons, List.map_cons, lie_mat_add, ih]

theorem expSU_mat (A : Lie N) : (expSU A : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp A.mat := rfl

theorem expSU_neg (A : Lie N) : expSU (-A) = (expSU A)⁻¹ := by
  symm
  rw [inv_eq_iff_mul_eq_one]
  refine Subtype.ext ?_
  show NormedSpace.exp A.mat * NormedSpace.exp (-A).mat = 1
  have hc : Commute A.mat (-A.mat) := Commute.neg_right (Commute.refl _)
  have h := NormedSpace.exp_add_of_commute hc
  rw [add_neg_cancel, NormedSpace.exp_zero] at h
  rw [lie_mat_neg]
  exact h.symm

theorem coe_list_prod (l : List (SU N)) :
    (((l.prod : SU N)).1 : Matrix (Fin N) (Fin N) ℂ) = (l.map Subtype.val).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; rfl

end Frob

theorem norm_list_sum_le' {E : Type*} [SeminormedAddCommGroup E] :
    ∀ l : List E, ‖l.sum‖ ≤ (l.map norm).sum
  | [] => by simp
  | a :: l => by
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_list_sum_le' l) _)

end YMFlow.M1.TreePoly
