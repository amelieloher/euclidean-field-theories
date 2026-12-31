module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Polynomial combinations with coefficients in a submodule (L8186–L8191) -/

public section

open Polynomial

namespace SigmaModel.FieldGraphTimeApprox

/-- A finite sum of scalar polynomials times vectors in a submodule has
monomial coefficients in the same submodule. -/
theorem polynomial_combination {F ι : Type*} [AddCommGroup F] [Module ℝ F] [Fintype ι]
    (S : Submodule ℝ F) (p : ι → ℝ[X]) (a : ι → F) (ha : ∀ i, a i ∈ S) :
    ∃ (k : ℕ) (b : Fin k → F), (∀ j, b j ∈ S) ∧
      ∀ t : ℝ, (∑ i, (p i).eval t • a i) = ∑ j : Fin k, t ^ j.val • b j := by
  classical
  let N := Finset.univ.sup (fun i => (p i).natDegree)
  let b : Fin (N + 1) → F := fun j => ∑ i, (p i).coeff j.val • a i
  refine ⟨N + 1, b, fun j => S.sum_mem (fun i _ => S.smul_mem _ (ha i)), ?_⟩
  intro t
  have heval (i : ι) :
      (p i).eval t = ∑ j : Fin (N + 1), (p i).coeff j.val * t ^ j.val := by
    rw [eval_eq_sum_range]
    rw [Fin.sum_univ_eq_sum_range (fun j => (p i).coeff j * t ^ j)]
    have hN : (p i).natDegree + 1 ≤ N + 1 :=
      Nat.succ_le_succ (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i))
    apply Finset.sum_subset (Finset.range_mono hN)
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (p i).natDegree < j), zero_mul]
  simp only [heval, Finset.sum_smul, b, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [mul_comm]

end SigmaModel.FieldGraphTimeApprox
