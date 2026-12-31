module

public import Phi44.Defs.S1011.Chains
public import Phi44.Defs.S12.WeakCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Gaussian generator on a cubic Wick monomial

The second derivatives cancel the contractions produced by the drift.
The resulting generator applies the precision matrix to each of the
three indices, as used in line 4796.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

private def cubicWick (C : Matrix X X ℝ) (i j k : X) (φ : X → ℝ) : ℝ :=
  φ i * φ j * φ k - C i j * φ k - C i k * φ j - C j k * φ i

private def coordDelta (i x : X) : ℝ := if i = x then 1 else 0

omit [Fintype X] in
private theorem cubic_delta_symm (x i : X) : coordDelta x i = coordDelta i x := by
  simp only [coordDelta, eq_comm]

omit [Fintype X] [DecidableEq X] in
private theorem cubic_coord_hasFDeriv (i : X) (φ : X → ℝ) :
    HasFDerivAt (fun ψ : X → ℝ => ψ i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) i) φ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) i).hasFDerivAt

private theorem cubic_wick_partial (C : Matrix X X ℝ) (i j k x : X) (φ : X → ℝ) :
    sitePartial x (cubicWick C i j k) φ =
      coordDelta i x * (φ j * φ k - C j k) +
      coordDelta j x * (φ i * φ k - C i k) +
      coordDelta k x * (φ i * φ j - C i j) := by
  have hi := cubic_coord_hasFDeriv i φ
  have hj := cubic_coord_hasFDeriv j φ
  have hk := cubic_coord_hasFDeriv k φ
  have h := ((((hi.mul hj).mul hk).sub (hk.const_mul (C i j))).sub (hj.const_mul (C i k))).sub
    (hi.const_mul (C j k))
  calc
    _ = _ := congrArg (fun L : (X → ℝ) →L[ℝ] ℝ => L (Pi.single x 1)) h.fderiv
    _ = _ := by
      simp only [_root_.add_apply, _root_.sub_apply,
        _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
        coordDelta, Pi.mul_apply]
      ring

private theorem cubic_wick_second (C : Matrix X X ℝ) (i j k x : X) (φ : X → ℝ) :
    sitePartial x (sitePartial x (cubicWick C i j k)) φ =
      2 * (coordDelta i x * coordDelta j x * φ k +
        coordDelta i x * coordDelta k x * φ j + coordDelta j x * coordDelta k x * φ i) := by
  rw [funext (cubic_wick_partial C i j k x)]
  have hi := cubic_coord_hasFDeriv i φ
  have hj := cubic_coord_hasFDeriv j φ
  have hk := cubic_coord_hasFDeriv k φ
  have h₁ := ((hj.mul hk).sub_const (C j k)).const_mul (coordDelta i x)
  have h₂ := ((hi.mul hk).sub_const (C i k)).const_mul (coordDelta j x)
  have h₃ := ((hi.mul hj).sub_const (C i j)).const_mul (coordDelta k x)
  calc
    _ = _ := congrArg (fun L : (X → ℝ) →L[ℝ] ℝ => L (Pi.single x 1)) ((h₁.add h₂).add h₃).fderiv
    _ = _ := by
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, coordDelta]
      ring

private theorem cubic_sum_delta (f : X → ℝ) (i : X) :
    ∑ x, coordDelta i x * f x = f i := by
  classical
  simp only [coordDelta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem cubic_sum_cov {A C : Matrix X X ℝ} (h : A * C = 1) (i j : X) :
    ∑ x, A i x * C x j = coordDelta i j := by
  simpa only [Matrix.mul_apply, Matrix.one_apply, coordDelta] using congrArg (fun M => M i j) h

private theorem cubic_replace_first {A C : Matrix X X ℝ} (h : A * C = 1) (i j k : X) (φ : X → ℝ) :
    ∑ x, A i x * cubicWick C x j k φ =
      (A *ᵥ φ) i * (φ j * φ k - C j k) - coordDelta i j * φ k - coordDelta i k * φ j := by
  have he (x : X) : A i x * cubicWick C x j k φ =
      (A i x * φ x) * (φ j * φ k - C j k) - (A i x * C x j) * φ k - (A i x * C x k) * φ j := by
    unfold cubicWick
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.sum_mul, cubic_sum_cov h, Matrix.mulVec, dotProduct]

omit [Fintype X] [DecidableEq X] in
private theorem cubic_swap_first_two (C : Matrix X X ℝ) (hC : C.IsSymm) (i j k : X) (φ : X → ℝ) :
    cubicWick C i j k φ = cubicWick C j i k φ := by
  unfold cubicWick
  rw [hC.apply i j]
  ring

omit [Fintype X] [DecidableEq X] in
private theorem cubic_rotate (C : Matrix X X ℝ) (hC : C.IsSymm) (i j k : X) (φ : X → ℝ) :
    cubicWick C i j k φ = cubicWick C k i j φ := by
  unfold cubicWick
  rw [hC.apply k i, hC.apply k j]
  ring

private theorem cubic_gaussian_generator_aux (A C : Matrix X X ℝ)
    (hC : C.IsSymm) (hAC : A * C = 1) (i j k : X) (φ : X → ℝ) :
    ∑ x, ((A *ᵥ φ) x * sitePartial x (cubicWick C i j k) φ -
      sitePartial x (sitePartial x (cubicWick C i j k)) φ) =
    (∑ x, A i x * cubicWick C x j k φ) +
    (∑ x, A j x * cubicWick C i x k φ) +
    (∑ x, A k x * cubicWick C i j x φ) := by
  have h₂ : (∑ x, A j x * cubicWick C i x k φ) =
      (A *ᵥ φ) j * (φ i * φ k - C i k) - coordDelta j i * φ k - coordDelta j k * φ i := by
    simp_rw [cubic_swap_first_two C hC i _ k φ]
    exact cubic_replace_first hAC j i k φ
  have h₃ : (∑ x, A k x * cubicWick C i j x φ) =
      (A *ᵥ φ) k * (φ i * φ j - C i j) - coordDelta k i * φ j - coordDelta k j * φ i := by
    simp_rw [cubic_rotate C hC i j _ φ]
    exact cubic_replace_first hAC k i j φ
  rw [cubic_replace_first hAC i j k φ, h₂, h₃]
  simp_rw [cubic_wick_second, cubic_wick_partial]
  have hsum (a b : X) (c : ℝ) :
      ∑ x, coordDelta a x * coordDelta b x * c = coordDelta b a * c := by
    simp_rw [mul_assoc, cubic_sum_delta]
  have hd (a : X) (c : ℝ) :
      ∑ x, (A *ᵥ φ) x * (coordDelta a x * c) = (A *ᵥ φ) a * c := by
    simp_rw [← mul_assoc, mul_comm ((A *ᵥ φ) _) _, mul_assoc, cubic_sum_delta]
    ring
  simp only [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hd, ← Finset.mul_sum, hsum]
  rw [cubic_delta_symm i j, cubic_delta_symm i k, cubic_delta_symm j k]
  ring

omit [Fintype X] [DecidableEq X] in
private theorem cubic_wick_eq (C : Matrix X X ℝ) (i j k : X) (φ : X → ℝ) :
    wickProduct C 3 ![i, j, k] φ = cubicWick C i j k φ := by
  change φ i * wickProduct C 2 ![j, k] φ -
      (∑ l : Fin 2, C i (![j, k] l) * φ (Fin.removeNth l ![j, k] 0)) = _
  have hh := wickProduct_two (fun x y => C x y) ![j, k] φ
  change φ i * wickProduct (fun x y => C x y) 2 ![j, k] φ -
      (∑ l : Fin 2, C i (![j, k] l) * φ (Fin.removeNth l ![j, k] 0)) = _
  rw [hh, Fin.sum_univ_two]
  change φ i * (φ j * φ k - C j k) - (C i j * φ k + C i k * φ j) = _
  unfold cubicWick
  ring

/-- The nonnegative Ornstein–Uhlenbeck generator preserves the cubic Wick
polynomials and acts by the precision matrix on each index. -/
public theorem cubic_gaussian_wick_generator (A C : Matrix X X ℝ)
    (hC : C.IsSymm) (hAC : A * C = 1) (i j k : X) (φ : X → ℝ) :
    ∑ x, ((A *ᵥ φ) x * sitePartial x (wickProduct C 3 ![i, j, k]) φ -
      sitePartial x (sitePartial x (wickProduct C 3 ![i, j, k])) φ) =
    (∑ x, A i x * wickProduct C 3 ![x, j, k] φ) +
    (∑ x, A j x * wickProduct C 3 ![i, x, k] φ) +
    (∑ x, A k x * wickProduct C 3 ![i, j, x] φ) := by
  simp_rw [show ∀ i j k : X, wickProduct C 3 ![i, j, k] = cubicWick C i j k from
    fun i j k => funext (cubic_wick_eq C i j k)]
  exact cubic_gaussian_generator_aux A C hC hAC i j k φ

end Phi44.Proofs
