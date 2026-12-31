module

public import SigmaModel.Statements.Gap.Summation

/-!
# `GapHigherRecurrence`: iteration of a recurrence with summable losses, P2:L6256–6260.
The product of the factors `1 + B d i` is bounded by the exponential of `B ∑ d i`.
No division by the microscopic energy occurs, so it may vanish.
-/

public section

namespace SigmaModel

/-- Exponential bound for the iterates, keeping the partial sum of the losses. -/
private theorem GapHigherRecurrence.le_exp_partial {J : ℕ} {B A : ℝ} {p d : ℕ → ℝ}
    (hp : ∀ i ≤ J, 0 ≤ p i) (h₀ : p 0 ≤ A) (hstep : ∀ i < J, p (i+1) ≤ (1+B*d i)*p i) :
    ∀ i ≤ J, p i ≤ Real.exp (B*∑ k ∈ Finset.range i, d k)*A := by
  intro i
  induction i with
  | zero => intro _; simpa using h₀
  | succ i ih =>
    intro hi
    have hiJ : i < J := by omega
    have hfac : 1+B*d i ≤ Real.exp (B*d i) := by
      linarith [Real.add_one_le_exp (B*d i)]
    calc
      p (i+1) ≤ (1+B*d i)*p i := hstep i hiJ
      _ ≤ Real.exp (B*d i)*(Real.exp (B*∑ k ∈ Finset.range i, d k)*A) :=
        mul_le_mul hfac (ih hiJ.le) (hp i hiJ.le) (Real.exp_pos _).le
      _ = Real.exp (B*∑ k ∈ Finset.range (i+1), d k)*A := by
        rw [Finset.sum_range_succ, mul_add, Real.exp_add]
        ring

/-- P2:L6256–6260. A nonnegative recurrence with summable losses stays bounded
by a constant, depending on `B` only, times the microscopic energy. -/
theorem GapHigherRecurrence.proof : GapHigherRecurrence.Stmt := by
  intro B hB
  have hB₀ : 0 ≤ B := by linarith
  refine ⟨Real.exp (B*B)*B, mul_pos (Real.exp_pos _) (by linarith), ?_⟩
  intro J E hE p d hp hd hsum h₀ hstep i hi
  have hpartial : (∑ k ∈ Finset.range i, d k) ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      (fun k hk _ => hd k (Finset.mem_range.mp hk))).trans hsum
  calc
    p i ≤ Real.exp (B*∑ k ∈ Finset.range i, d k)*(B*E) :=
      GapHigherRecurrence.le_exp_partial hp h₀ hstep i hi
    _ ≤ Real.exp (B*B)*(B*E) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpartial hB₀)) (mul_nonneg hB₀ hE)
    _ = Real.exp (B*B)*B*E := by ring

end SigmaModel
