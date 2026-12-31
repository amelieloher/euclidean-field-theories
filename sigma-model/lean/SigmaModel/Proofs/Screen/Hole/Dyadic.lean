module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted dyadic summation for the ball estimates at L5886–L5889. -/

public section

namespace SigmaModel.ScreenHole

/-- Sum a nonnegative weight against a function bounded on dyadic shells,
using only a bound for the weighted mass of the enclosing balls. -/
theorem weighted_dyadic_sum {ι : Type} [Fintype ι] (dist : ι → ℕ)
    (R M : ℕ) (hR : 0 < R) (e a : ι → ℝ) (he : ∀ x, 0 ≤ e x)
    (hsupp : ∀ x, dist x < R ∨ M < dist x → a x = 0)
    (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hle : ∀ x k, R * 2^k ≤ dist x → dist x < R * 2^(k+1) → a x ≤ b k)
    (H : ℝ) (hball : ∀ k : ℕ,
      ∑ x ∈ Finset.univ.filter (fun x => dist x ≤ R * 2^(k+1)), e x ≤
        H * (R * 2^(k+1) : ℕ)^2) :
    ∑ x, e x * a x ≤ ∑ k ∈ Finset.range (Nat.log 2 (M / R) + 1),
      H * (R * 2^(k+1) : ℕ)^2 * b k := by
  classical
  let N := Nat.log 2 (M / R)
  let S (k : ℕ) := Finset.univ.filter (fun x => dist x ≤ R * 2^(k+1))
  have hpoint (x : ι) : a x ≤
      ∑ k ∈ Finset.range (N+1), if x ∈ S k then b k else 0 := by
    by_cases h : dist x < R ∨ M < dist x
    · rw [hsupp x h]
      exact Finset.sum_nonneg fun k _ => by split; exact hb _; exact le_rfl
    have hd : R ≤ dist x ∧ dist x ≤ M := by omega
    let k := Nat.log 2 (dist x / R)
    have hq : 0 < dist x / R := Nat.div_pos hd.1 hR
    have hk : k ≤ N := Nat.log_mono_right (Nat.div_le_div_right hd.2)
    have h₁ : R * 2^k ≤ dist x := by
      simpa [k, mul_comm] using (Nat.le_div_iff_mul_le hR).mp
        (Nat.pow_log_le_self 2 hq.ne')
    have h₂ : dist x < R * 2^(k+1) := by
      have h' := (Nat.div_lt_iff_lt_mul hR).mp
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (dist x / R))
      simpa [mul_comm, k] using h'
    refine (hle x k h₁ h₂).trans ?_
    have hs : x ∈ S k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂.le⟩
    calc
      b k = (if x ∈ S k then b k else 0) := by simp [hs]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if x ∈ S j then b j else 0)
        (fun j _ => by split; exact hb _; exact le_rfl)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  calc
    _ ≤ ∑ x, e x * (∑ k ∈ Finset.range (N+1), if x ∈ S k then b k else 0) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (he x)
    _ = ∑ k ∈ Finset.range (N+1), ∑ x, if x ∈ S k then e x * b k else 0 := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have hs : Finset.univ.filter (fun x => x ∈ S k) = S k := by simp
      rw [hs]
      exact mul_le_mul_of_nonneg_right (hball k) (hb k)

end SigmaModel.ScreenHole
