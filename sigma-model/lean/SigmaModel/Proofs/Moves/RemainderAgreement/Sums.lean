module

public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import SigmaModel.Proofs.Drift.FiniteSide.Scales

/-! Summable pair budgets for the kernel tail in P2:L1186. -/

public section

namespace SigmaModel.CompactRemainder

open CompactQuartic Finset

/-- Two exponential bounds can retain half of each rate in a common bound. -/
theorem exponential_interpolation {a B C u v : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₁ : a ≤ B * Real.exp (-2 * u)) (h₂ : a ≤ C * Real.exp (-2 * v)) :
    a ≤ (B + C) * Real.exp (-u) * Real.exp (-v) := by
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total v u with h | h
  · refine h₁.trans ?_
    have h' : Real.exp (-2 * u) ≤ Real.exp (-u + -v) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left h' hB).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  · refine h₂.trans ?_
    have h' : Real.exp (-2 * v) ≤ Real.exp (-u + -v) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left h' hC).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

/-- A symmetric sum supported on pairs meeting a set is controlled by twice
the sum of the absolute row masses over that set. -/
theorem sum_symmetric_support {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (f : X → X → ℝ) {M : ℝ}
    (hsym : ∀ x y, f x y = f y x)
    (hz : ∀ x ∉ A, ∀ y ∉ A, f x y = 0)
    (hrow : ∀ x ∈ A, ∑ y, |f x y| ≤ M) :
    |∑ x, ∑ y, f x y| ≤ 2 * A.card * M := by
  classical
  let g (x y : X) : ℝ := if x ∈ A then |f x y| else 0
  have h (x y : X) : |f x y| ≤ g x y + g y x := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [g, hx, hy, ite_true]
      linarith [abs_nonneg (f y x)]
    · simp [g, hx, hy]
    · simp [g, hx, hy, hsym x y]
    · simp [g, hx, hy, hz x hx y hy]
  have hsum : ∑ x, ∑ y, g x y ≤ A.card * M := by
    calc
      _ = ∑ x ∈ A, ∑ y, |f x y| := by
        simp only [g, sum_ite_irrel, sum_const_zero, ← sum_filter]
        simp
      _ ≤ _ := by simpa using sum_le_sum (fun x hx => hrow x hx)
  calc
    _ ≤ ∑ x, ∑ y, |f x y| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, (g x y + g y x) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
    _ = 2 * ∑ x, ∑ y, g x y := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun x y => g y x)]
      ring
    _ ≤ _ := by linarith

/-- Quadratic-polynomial exponential row mass, uniform in the side. -/
theorem exp_square_mass {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, (1 + (siteDist x y : ℝ) ^ 2) * Real.exp (-a * siteDist x y) ≤ M := by
  obtain ⟨M, hM, hmass⟩ := exp_mass (half_pos ha)
  refine ⟨(1 + 2 / (a / 2) ^ 2) * M, by positivity, ?_⟩
  intro R _ x
  calc
    _ ≤ ∑ y, (1 + 2 / (a / 2) ^ 2) * Real.exp (-(a / 2) * siteDist x y) := by
      apply sum_le_sum
      intro y _
      let d := (siteDist x y : ℝ)
      have hd : 0 ≤ d := Nat.cast_nonneg _
      have h := DriftFiniteSide.absorb_side_power ha hd 2
      norm_num [Nat.factorial] at h
      have he : Real.exp (-a * d) ≤ Real.exp (-(a / 2) * d) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      change (1 + d ^ 2) * Real.exp (-a * d) ≤ _
      simpa only [add_mul, one_mul, neg_mul] using add_le_add he h
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hmass R x) (by positivity)

end SigmaModel.CompactRemainder
