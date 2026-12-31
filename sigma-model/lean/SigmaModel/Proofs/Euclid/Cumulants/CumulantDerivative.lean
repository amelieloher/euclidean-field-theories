module

public import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Differentiating formal cumulants with moving factors, P2:L2610–2614. -/

public section

open Finset SigmaModel.Bg.Cumulants

namespace SigmaModel.EuclidCumulants

variable {J : Type*} [DecidableEq J]

private theorem moving_sum {s : Finset J} (P : Finpartition s)
    (M : Finset J → ℝ) (N : J → Finset J → ℝ)
    (hN : ∀ i ∈ s, ∀ B ⊆ s, i ∉ B → N i B = M B) :
    (∑ B ∈ P.parts, (∑ i ∈ B, N i B) * ∏ C ∈ P.parts.erase B, M C) =
      ∑ i ∈ s, ∏ C ∈ P.parts, N i C := by
  conv_rhs =>
    arg 1
    rw [← P.biUnion_parts]
  rw [sum_biUnion P.disjoint]
  apply sum_congr rfl
  intro B hB
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_prod_erase P.parts (N i) hB]
  congr 1
  apply prod_congr rfl
  intro C hC
  symm
  apply hN i (P.le hB hi) C (P.le (mem_of_mem_erase hC))
  intro hic
  exact ne_of_mem_erase hC (P.eq_of_mem_parts (mem_of_mem_erase hC) hB hic hi)

/-- A derivative of a cumulant inserts the score as a new slot and differentiates
each old slot once. The identity only uses finite moment polynomials. -/
theorem hasDerivAt_moving_cumulant {s : Finset J} {a : J} (ha : a ∉ s)
    (hs : s.Nonempty) (M : ℝ → Finset J → ℝ) (N : J → Finset J → ℝ)
    (t c : ℝ) (hN : ∀ i ∈ s, ∀ B ⊆ s, i ∉ B → N i B = M t B)
    (hM : ∀ B ⊆ s, HasDerivAt (fun u => M u B)
      (c * (M t (insert a B) - M t {a} * M t B) + ∑ i ∈ B, N i B) t) :
    HasDerivAt (fun u => subsetCumulant (M u) s)
      (c * subsetCumulant (M t) (insert a s) + ∑ i ∈ s, subsetCumulant (N i) s) t := by
  classical
  unfold subsetCumulant
  rw [partitionSum_insert ha hs, mul_sum, sum_comm (s := s), ← sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro P _
  have h := (HasDerivAt.fun_finsetProd (u := P.parts)
    (fun B hB => hM B (P.le hB))).const_mul
      ((-1 : ℝ) ^ (#P.parts-1) * (#P.parts-1).factorial)
  convert h using 1
  rw [← mul_assoc, mul_comm c, mul_assoc, ← mul_sum, ← mul_add,
    ← moving_sum P _ _ hN]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  simp only [smul_eq_mul]
  ring

end SigmaModel.EuclidCumulants
