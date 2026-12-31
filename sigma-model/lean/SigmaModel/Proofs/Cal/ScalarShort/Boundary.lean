module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Wrapped square boundary estimate for CalScalarShort, P2:L5031–5036

The estimates apply to translated parametrized squares in any additive commutative group.
The two coordinate directions can have finite order.
-/

public section

namespace SigmaModel.CalScalarShort

open Finset

variable {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E]

private theorem norm_add_zsmul_sub_le (f : G → E) (u : G) {A : ℝ}
    (h : ∀ x, ‖f (x + u) - f x‖ ≤ A) (o : G) (m : ℤ) :
    ‖f (o + m • u) - f o‖ ≤ (m.natAbs : ℝ) * A := by
  have natStep (x : G) (n : ℕ) : ‖f (x + n • u) - f x‖ ≤ (n : ℝ) * A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f (x + n • u)) _).trans
        (add_le_add (h _) ih |>.trans_eq (add_comm _ _))
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul, Int.natAbs_natCast] using natStep o n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by simp [Int.negSucc_eq],
      neg_zsmul, natCast_zsmul, Int.natAbs_neg, Int.natAbs_natCast]
    have hn := natStep (o + -((n+1 : ℕ) • u)) (n+1)
    rw [neg_add_cancel_right, norm_sub_rev] at hn
    exact hn

/-- Bound displacement by two integer coordinate steps using uniform bounds for single steps. -/
theorem norm_add_two_zsmul_sub_le (f : G → E) (u v : G) {A B : ℝ}
    (hu : ∀ x, ‖f (x + u) - f x‖ ≤ A) (hv : ∀ x, ‖f (x + v) - f x‖ ≤ B)
    (o : G) (m n : ℤ) :
    ‖f (o + (m • u + n • v)) - f o‖ ≤ (m.natAbs : ℝ) * A + (n.natAbs : ℝ) * B := by
  rw [← add_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f (o + m • u)) _).trans
    ((add_le_add (norm_add_zsmul_sub_le f v hv _ n)
      (norm_add_zsmul_sub_le f u hu _ m)).trans_eq (add_comm _ _))

/-- Counting-measure sum over a square of offsets, with multiplicities in the event of wrap. -/
@[expose] def offsetSquareSum (u v : G) (l : ℕ) (f : G → E) (o : G) : E :=
  ∑ a ∈ range l, ∑ b ∈ range l, f (o + a • u + b • v)

private theorem offsetSquareSum_step (u v : G) (l : ℕ) (f : G → E) (o : G) :
    offsetSquareSum u v l f (o + u) - offsetSquareSum u v l f o =
      ∑ b ∈ range l, (f (o + l • u + b • v) - f (o + b • v)) := by
  unfold offsetSquareSum
  rw [sum_comm (s := range l) (t := range l),
    sum_comm (s := range l) (t := range l) (f := fun a b => f (o + a • u + b • v)),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [← sum_sub_distrib]
  calc
    ∑ a ∈ range l, (f (o + u + a • u + b • v) - f (o + a • u + b • v)) =
        ∑ a ∈ range l, (f (o + (a+1) • u + b • v) - f (o + a • u + b • v)) := by
      apply sum_congr rfl
      intro a _
      rw [succ_nsmul]
      congr 2
      abel
    _ = _ := by
      simpa using sum_range_sub (fun a : ℕ => f (o + a • u + b • v)) l

private theorem offsetSquareSum_swap (u v : G) (l : ℕ) (f : G → E) (o : G) :
    offsetSquareSum u v l f o = offsetSquareSum v u l f o := by
  unfold offsetSquareSum
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  congr 1
  abel

private theorem norm_offsetSquareSum_step_le (u v : G) (l : ℕ) (f : G → E) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (o : G) :
    ‖offsetSquareSum u v l f (o + u) - offsetSquareSum u v l f o‖ ≤ 2 * l * M := by
  rw [offsetSquareSum_step]
  calc
    _ ≤ ∑ b ∈ range l, ‖f (o + l • u + b • v) - f (o + b • v)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ range l, (M + M) := sum_le_sum fun b _ =>
      (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- The centered second difference summed over a square costs one factor of its side length. -/
theorem norm_offsetSquareSum_second_le (u v : G) (l : ℕ) (f : G → E) {A : ℝ}
    (hu : ∀ x, ‖f (x + u) - f x‖ ≤ A) (hv : ∀ x, ‖f (x + v) - f x‖ ≤ A)
    (o : G) (m n : ℤ) :
    let z := m • u + n • v
    ‖offsetSquareSum u v l (fun x => f (x + z) + f (x - z) - (f x + f x)) o‖ ≤
      2 * l * ((m.natAbs : ℝ) + n.natAbs)^2 * A := by
  dsimp only
  let z := m • u + n • v
  let Z := (m.natAbs : ℝ) + n.natAbs
  let F := fun x => f (x + z) - f x
  have hF (x : G) : ‖F x‖ ≤ Z * A := by
    simpa only [F, Z, z, add_mul] using norm_add_two_zsmul_sub_le f u v hu hv x m n
  have h₁ := norm_offsetSquareSum_step_le u v l F hF
  have h₂ (x : G) := norm_offsetSquareSum_step_le v u l F hF x
  simp only [← offsetSquareSum_swap u v] at h₂
  have h := norm_add_two_zsmul_sub_le (offsetSquareSum u v l F) u v h₁ h₂ (o - z) m n
  change ‖offsetSquareSum u v l F (o - z + z) -
    offsetSquareSum u v l F (o - z)‖ ≤ _ at h
  rw [sub_add_cancel] at h
  have heq : offsetSquareSum u v l (fun x => f (x + z) + f (x - z) - (f x + f x)) o =
      offsetSquareSum u v l F o - offsetSquareSum u v l F (o - z) := by
    unfold offsetSquareSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    dsimp only [F]
    rw [show o - z + a • u + b • v + z = o + a • u + b • v by abel,
      show o - z + a • u + b • v = o + a • u + b • v - z by abel]
    abel
  rw [heq]
  convert h using 1
  dsimp only [Z]
  ring

end SigmaModel.CalScalarShort
