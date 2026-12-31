module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adjacent swaps for RotWordSymmetric

Commuting adjacent directions at L3002 and L3269 costs one commutator.
A bound on the number of swaps depends on the word length alone.
-/

public section

namespace SigmaModel.Bg.RotationWords

inductive SwapChain {α : Type*} : ℕ → List α → List α → Prop where
  | refl (l : List α) : SwapChain 0 l l
  | step (p : List α) (x y : α) (s : List α) {k : ℕ} {l : List α} :
      SwapChain k (p ++ y :: x :: s) l → SwapChain (k + 1) (p ++ x :: y :: s) l

theorem SwapChain.cons {α : Type*} {a : List α} {b : List α} {k : ℕ} (x : α)
    (h : SwapChain k a b) : SwapChain k (x :: a) (x :: b) := by
  induction h with
  | refl l => exact .refl _
  | step p u v s _ ih => exact .step (x :: p) u v s ih

theorem SwapChain.trans {α : Type*} {a b c : List α} {k j : ℕ}
    (h₁ : SwapChain k a b) (h₂ : SwapChain j b c) : SwapChain (k + j) a c := by
  induction h₁ with
  | refl l => simpa only [Nat.zero_add] using h₂
  | step p u v s _ ih =>
    rw [Nat.add_right_comm]
    exact .step p u v s (ih h₂)

theorem exists_swapChain {α : Type*} {a b : List α} (h : a.Perm b) :
    ∃ k, SwapChain k a b := by
  induction h with
  | nil => exact ⟨0, .refl _⟩
  | cons x _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, hk.cons x⟩
  | swap x y l => exact ⟨1, .step [] y x l (.refl _)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨k, hk⟩ := ih₁
    obtain ⟨j, hj⟩ := ih₂
    exact ⟨k + j, hk.trans hj⟩

theorem exists_uniform_swapChain (r : ℕ) :
    ∃ k, ∀ σ : Equiv.Perm (Fin r),
      ∃ j ≤ k, SwapChain j (List.ofFn id) (List.ofFn σ) := by
  classical
  have he (σ : Equiv.Perm (Fin r)) : ∃ j, SwapChain j (List.ofFn id) (List.ofFn σ) :=
    exists_swapChain (σ.ofFn_comp_perm id).symm
  choose j hj using he
  exact ⟨Finset.univ.sup j, fun σ => ⟨j σ, Finset.le_sup (Finset.mem_univ σ), hj σ⟩⟩

theorem SwapChain.norm_sub_le {α E : Type*} [SeminormedAddCommGroup E] {a b : List α}
    {k r : ℕ} (h : SwapChain k a b) (T : List α → E) (D : ℝ) (hr : a.length = r)
    (hstep : ∀ p x y s, (p ++ x :: y :: s : List α).length = r →
      ‖T (p ++ x :: y :: s) - T (p ++ y :: x :: s)‖ ≤ D) :
    ‖T a - T b‖ ≤ k * D := by
  induction h with
  | refl l => simp
  | step p u v s _ ih =>
    have hr' : (p ++ v :: u :: s).length = r := by simpa using hr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T (p ++ v :: u :: s)) _).trans ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * D) D]
    exact add_le_add (hstep p u v s hr) (ih hr')

end SigmaModel.Bg.RotationWords
