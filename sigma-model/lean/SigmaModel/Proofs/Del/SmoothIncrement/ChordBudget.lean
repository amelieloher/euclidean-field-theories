module

public import SigmaModel.Proofs.Del.SmoothIncrement.Chords
public import SigmaModel.Proofs.Del.SmoothIncrement.Energy
import all SigmaModel.Proofs.Del.SmoothIncrement.Energy
public import SigmaModel.Proofs.Compact.Increment.Geometry

/-!
# Changed chord sums for DelSmoothIncrement
P2:L4480–4486. The difference of squared chords is supported on pairs with
a changed endpoint. Its absolute size is quadratic in the scaled distance.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open Compact Del Bg.PathGeometry

noncomputable section

variable {R : ℕ} [NeZero R] {r h B : ℝ} {o : Site R R}

theorem chordIncrement_bound (H : Window r h R) {q q' : Spins R 3}
    {v w : JoinContField} (Q : Sample r h B o v q) (Q' : Sample r h B o w q')
    (hB : 0 ≤ B) {x y : Site R R}
    (hx : x ∈ ball o (Nat.ceil (r / h)) ∨ y ∈ ball o (Nat.ceil (r / h))) :
    |chordIncrement q q' x y| ≤ 2 * (B + 2) ^ 2 * h ^ 2 * (siteDist x y : ℝ) ^ 2 := by
  have hp := pow_le_pow_left₀ (norm_nonneg _) (Q.touching_bound H hB hx) 2
  have hp' := pow_le_pow_left₀ (norm_nonneg _) (Q'.touching_bound H hB hx) 2
  unfold chordIncrement
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hp, hp'])

omit [NeZero R] in
theorem Window.changed_card (H : Window r h R) (o : Site R R) :
    ((ball o (Nat.ceil (r / h))).card : ℝ) * h ^ 2 ≤ (2 * r + 3) ^ 2 := by
  have hp : ((ball o (Nat.ceil (r / h))).card : ℝ) ≤
      (2 * (Nat.ceil (r / h) : ℝ) + 1) ^ 2 := by
    exact_mod_cast ball_card_le_square o (Nat.ceil (r / h))
  calc
    _ ≤ (2 * (Nat.ceil (r / h) : ℝ) + 1) ^ 2 * h ^ 2 := by gcongr
    _ = (2 * (h * (Nat.ceil (r / h) : ℝ)) + h) ^ 2 := by ring
    _ ≤ (2 * r + 3) ^ 2 := by
      have hh := H.spacing
      exact pow_le_pow_left₀ (by positivity) (by linarith [H.ceil_bound, H.spacing_le]) 2

/-- Summing a pair bound charged to either endpoint counts a one-site budget twice. -/
theorem sum_endpoint_bound {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (f k : X → X → ℝ) (w : X → ℝ) {M : ℝ}
    (hk : ∀ x y, k x y = k y x) (hw : ∀ x, 0 ≤ w x)
    (hm : ∀ x, ∑ y, k x y ≤ M)
    (hf : ∀ x y, |f x y| ≤
      ((if x ∈ A then w x else 0) + (if y ∈ A then w y else 0)) * k x y) :
    |∑ x, ∑ y, f x y| ≤ 2 * M * ∑ x ∈ A, w x := by
  classical
  let a x := if x ∈ A then w x else 0
  have ha (x : X) : 0 ≤ a x := by dsimp [a]; split <;> simp [hw]
  have hr : (∑ x, ∑ y, a x * k x y) ≤ M * ∑ x ∈ A, w x := by
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ x, a x * M := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hm x) (ha x)
      _ = _ := by
        rw [← Finset.sum_mul, mul_comm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
  have hc : (∑ x, ∑ y, a y * k x y) = ∑ x, ∑ y, a x * k x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hk y x]
  calc
    _ ≤ ∑ x, ∑ y, |f x y| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, (a x + a y) * k x y :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hf x y
    _ ≤ _ := by simp only [add_mul, Finset.sum_add_distrib, hc]; linarith

end
end SigmaModel.DelSmoothIncrement
