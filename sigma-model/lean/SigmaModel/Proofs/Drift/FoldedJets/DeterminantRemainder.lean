module

public import SigmaModel.Proofs.Bg.Gauss.Algebra.LogDet
import all SigmaModel.Proofs.Bg.Gauss.Algebra.LogDet

/-!
# Quadratic log determinant truncation, L1919 and L2225–2227.
The row bound is quadratic in the noise scale at alignment.
-/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

theorem logdet_quadratic_remainder {X : Type} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hA : ∀ x, ∑ y, |A x y| ≤ q) :
    |Real.log (1+A).det - (A.trace - (A^2).trace/2)| ≤
      Fintype.card X * q^3 / (1-q) := by
  let a (k : ℕ) := (-1 : ℝ)^k * (A^(k+1)).trace / ((k : ℝ)+1)
  obtain ⟨_, hs, he⟩ := Bg.LogDetSeries.proof A q hq hq' hA
  change Summable a at hs
  change Real.log (1+A).det = ∑' k, a k at he
  have hab (k : ℕ) : |a (k+2)| ≤ (Fintype.card X : ℝ)*q^3*q^k := by
    have h := Bg.tracePowBound A (q := q) (by simpa only [Real.norm_eq_abs] using hA) (k+3)
    rw [Real.norm_eq_abs] at h
    dsimp only [a]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hm : 1 ≤ |(((k+2 : ℕ) : ℝ)+1)| := by
      rw [abs_of_nonneg (by positivity)]
      norm_num
      positivity
    refine (div_le_self (abs_nonneg _) hm).trans ?_
    change |(A^(k+3)).trace| ≤ _
    refine h.trans ?_
    rw [pow_add, mul_comm (q^k), mul_assoc]
  have hg : Summable (fun k : ℕ => (Fintype.card X : ℝ)*q^3*q^k) :=
    (summable_geometric_of_lt_one hq hq').mul_left _
  have ht : Summable (fun k : ℕ => |a (k+2)|) :=
    hg.of_nonneg_of_le (fun _ => abs_nonneg _) hab
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [he, ← hsplit]
  have hf : ∑ k ∈ Finset.range 2, a k = A.trace - (A^2).trace/2 := by
    norm_num [a,Finset.sum_range_succ]
    ring
  rw [hf, add_sub_cancel_left]
  calc
    |∑' k, a (k+2)| ≤ ∑' k, |a (k+2)| := by
      have hnorm : Summable (fun k : ℕ => ‖a (k+2)‖) := by
        simp only [Real.norm_eq_abs]
        exact ht
      exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, (Fintype.card X : ℝ)*q^3*q^k :=
      ht.tsum_le_tsum hab hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq']; ring

end SigmaModel.DriftFoldedJets
