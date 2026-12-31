module

public import SigmaModel.Statements.Bg.Oper.Chessboard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Chessboard estimate on even cyclic grids

Proves `SigmaModel.Bg.Chessboard.Stmt` from the two cut inequalities at L2799–L2803.
The limit for nonnegative tests is as in L3229.



-/

public section

open Finset

namespace SigmaModel.Bg
namespace Chessboard

variable {a : ℕ} [NeZero a]

private def half (c x : ZMod (2 * a)) : Prop := (x - c).val < a

omit [NeZero a] in
private theorem half_nat (c : ZMod (2 * a)) {k : ℕ} (hk : k < 2 * a) : half c (c + k) ↔ k < a := by
  unfold half
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk]

/-- The two halves as `c + k` and `c - 1 - k`, `k < a`. -/
private def split (c : ZMod (2 * a)) : Fin a ⊕ Fin a → ZMod (2 * a)
  | .inl k => c + (k : ℕ)
  | .inr k => c - 1 - (k : ℕ)

omit [NeZero a] in
private theorem split_inr (c : ZMod (2 * a)) (k : ℕ) (hk : k < a) :
    c - 1 - (k : ZMod (2 * a)) = c + ((2 * a - 1 - k : ℕ) : ZMod (2 * a)) := by
  have h : ((2 * a - 1 - k : ℕ) : ZMod (2 * a)) + (k : ZMod (2 * a)) + 1 = 0 := by
    have : (2 * a - 1 - k) + k + 1 = 2 * a := by omega
    exact_mod_cast (congrArg (Nat.cast : ℕ → ZMod (2 * a)) this).trans (by simp)
  linear_combination -h

omit [NeZero a] in
private theorem half_inl (c : ZMod (2 * a)) (k : Fin a) : half c (split c (.inl k)) := by
  have := k.2
  exact (half_nat c (by omega)).2 k.2

omit [NeZero a] in
private theorem half_inr (c : ZMod (2 * a)) (k : Fin a) : ¬ half c (split c (.inr k)) := by
  have := k.2
  change ¬ half c (c - 1 - _)
  rw [split_inr c k k.2, half_nat c (by omega)]
  omega

omit [NeZero a] in
private theorem refl_inl (c : ZMod (2 * a)) (k : Fin a) :
    reflect c (split c (.inl k)) = split c (.inr k) := by
  unfold reflect split; ring

omit [NeZero a] in
private theorem refl_inr (c : ZMod (2 * a)) (k : Fin a) :
    reflect c (split c (.inr k)) = split c (.inl k) := by
  unfold reflect split; ring

omit [NeZero a] in
private theorem split_injective (c : ZMod (2 * a)) : Function.Injective (split c) := by
  have key : ∀ k l : Fin a, split c (.inl k) = split c (.inl l) → k = l := by
    intro k l h
    have h1 : ((k : ℕ) : ZMod (2 * a)) = (l : ℕ) := add_left_cancel h
    have h2 := congrArg ZMod.val h1
    have := k.2
    have := l.2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    exact Fin.ext h2
  rintro (k | k) (l | l) h
  · rw [key k l h]
  · exact absurd (h ▸ half_inl c k) (half_inr c l)
  · exact absurd (h.symm ▸ half_inl c l) (half_inr c k)
  · rw [key k l]
    have := congrArg (reflect c) h
    rwa [refl_inr, refl_inr] at this

private noncomputable def splitEquiv (c : ZMod (2 * a)) : Fin a ⊕ Fin a ≃ ZMod (2 * a) :=
  Equiv.ofBijective (split c) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨split_injective c, by simp [ZMod.card]; ring⟩)

private theorem sum_split (c : ZMod (2 * a)) (g : ZMod (2 * a) → ℝ) :
    ∑ x, g x = ∑ k ∈ range a, (g (c + k) + g (c - 1 - k)) := by
  rw [← (splitEquiv c).sum_comp, Fintype.sum_sum_type, ← sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range (fun k => g (c + k) + g (c - 1 - k))]
  rfl

section
variable {F : Type*} (c : ZMod (2 * a)) (f : ZMod (2 * a) → F)

omit [NeZero a] in
private theorem plus_l {k : ℕ} (hk : k < a) : plus c f (c + k) = f (c + k) :=
  ite_eq_left (half_inl c ⟨k, hk⟩)
omit [NeZero a] in
private theorem plus_r {k : ℕ} (hk : k < a) : plus c f (c - 1 - k) = f (c + k) :=
  (ite_eq_right (half_inr c ⟨k, hk⟩)).trans (congrArg f (refl_inr c ⟨k, hk⟩))
omit [NeZero a] in
private theorem minus_l {k : ℕ} (hk : k < a) : minus c f (c + k) = f (c - 1 - k) :=
  (ite_eq_left (half_inl c ⟨k, hk⟩)).trans (congrArg f (refl_inl c ⟨k, hk⟩))
omit [NeZero a] in
private theorem minus_r {k : ℕ} (hk : k < a) : minus c f (c - 1 - k) = f (c - 1 - k) :=
  ite_eq_right (half_inr c ⟨k, hk⟩)

/-- Every label of `f` occurs twice in the pair of reflected arrays. -/
private theorem sum_plus_minus (g : F → ℝ) :
    ∑ x, g (plus c f x) + ∑ x, g (minus c f x) = 2 * ∑ x, g (f x) := by
  rw [sum_split c, sum_split c, sum_split c fun x => g (f x), ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [plus_l c f hk, plus_r c f hk, minus_l c f hk, minus_r c f hk]; ring
end

/-- The number of walls of an array: bonds with different labels. -/
private def walls {F : Type*} [DecidableEq F] (f : ZMod (2 * a) → F) : ℝ :=
  ∑ x, if f x = f (x + 1) then 0 else 1

private theorem walls_split {F : Type*} [DecidableEq F] (c : ZMod (2 * a)) (f : ZMod (2 * a) → F) :
    walls f = ∑ k ∈ range (a - 1), ((if f (c + k) = f (c + k + 1) then 0 else 1)
        + (if f (c - 1 - (k + 1 : ℕ)) = f (c - 1 - k) then (0 : ℝ) else 1))
      + ((if f (c - 1) = f c then 0 else 1)
        + (if f (c + (a - 1 : ℕ)) = f (c - 1 - (a - 1 : ℕ)) then 0 else 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by have := NeZero.ne a; omega⟩
  rw [walls, sum_split c, sum_add_distrib, sum_range_succ, sum_range_succ', Nat.add_sub_cancel,
    sum_add_distrib]
  have e1 : c + (m : ZMod (2 * (m + 1))) + 1 = c - 1 - m := by
    have : ((2 * (m + 1) : ℕ) : ZMod (2 * (m + 1))) = 0 := by simp
    push_cast at this
    linear_combination this
  have e2 : ∀ k : ℕ, c - 1 - ((k + 1 : ℕ) : ZMod (2 * (m + 1))) + 1 = c - 1 - k := by
    intro k; push_cast; ring
  have e3 : c - 1 - ((0 : ℕ) : ZMod (2 * (m + 1))) = c - 1 := by simp
  simp only [e1, e2, e3, sub_add_cancel]
  ring

/-- At a wall one of the two reflected arrays has fewer walls. -/
private theorem reflected_walls_bound {F : Type*} [DecidableEq F] (c : ZMod (2 * a))
    (f : ZMod (2 * a) → F) (h : f (c - 1) ≠ f c) :
    walls (plus c f) + walls (minus c f) + 2 ≤ 2 * walls f := by
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have s0 : ∀ g : ZMod (2 * a) → F, g (c - 1) = g (c - 1 - (0 : ℕ)) := by simp
  have t0 : ∀ g : ZMod (2 * a) → F, g c = g (c + (0 : ℕ)) := by simp
  have key : ∀ k ∈ range (a - 1),
      ((if plus c f (c + k) = plus c f (c + k + 1) then 0 else 1)
        + (if plus c f (c - 1 - (k + 1 : ℕ)) = plus c f (c - 1 - k) then (0 : ℝ) else 1))
      + ((if minus c f (c + k) = minus c f (c + k + 1) then 0 else 1)
        + (if minus c f (c - 1 - (k + 1 : ℕ)) = minus c f (c - 1 - k) then (0 : ℝ) else 1))
      = 2 * ((if f (c + k) = f (c + k + 1) then 0 else 1)
        + (if f (c - 1 - (k + 1 : ℕ)) = f (c - 1 - k) then (0 : ℝ) else 1)) := by
    intro k hk
    have hk := mem_range.1 hk
    have h0 : k < a := by omega
    have h1 : k + 1 < a := by omega
    have e : c + (k : ZMod (2 * a)) + 1 = c + ((k + 1 : ℕ) : ZMod (2 * a)) := by push_cast; ring
    rw [e, plus_l c f h0, plus_l c f h1, plus_r c f h0, plus_r c f h1, minus_l c f h0,
      minus_l c f h1, minus_r c f h0, minus_r c f h1]
    simp only [eq_comm (a := f (c + (k + 1 : ℕ))), eq_comm (a := f (c - 1 - (k + 1 : ℕ)))]
    ring
  have hS := sum_congr rfl key
  rw [sum_add_distrib, ← mul_sum] at hS
  rw [walls_split c (plus c f), walls_split c (minus c f), walls_split c f,
    s0 (plus c f), t0 (plus c f), s0 (minus c f), t0 (minus c f), plus_l c f ha, plus_r c f ha,
    minus_l c f ha, minus_r c f ha, plus_l c f (Nat.sub_lt ha one_pos),
    plus_r c f (Nat.sub_lt ha one_pos), minus_l c f (Nat.sub_lt ha one_pos),
    minus_r c f (Nat.sub_lt ha one_pos)]
  simp only [ite_true, ite_eq_right h, add_zero]
  have : (0 : ℝ) ≤ if f (c + (a - 1 : ℕ)) = f (c - 1 - (a - 1 : ℕ)) then 0 else 1 := by
    split_ifs <;> norm_num
  linarith

/-- Bound the weight of an array by the mean of the weights of its constant arrays. -/
private theorem chessboard_additive {F : Type*} (L : (ZMod (2 * a) → F) → ℝ)
    (h : ∀ c f, 2 * L f ≤ L (plus c f) + L (minus c f)) (f : ZMod (2 * a) → F) :
    (2 * a : ℕ) * L f ≤ ∑ x, L (fun _ => f x) := by
  classical
  -- Index the labels by their original positions to obtain a finite search space.
  let G : (ZMod (2 * a) → ZMod (2 * a)) → ℝ :=
    fun j => (2 * a : ℕ) * L (f ∘ j) - ∑ x, L (fun _ => f (j x))
  have hG : ∀ c j, 2 * G j ≤ G (plus c j) + G (minus c j) := by
    intro c j
    have h1 := h c (f ∘ j)
    have e1 : plus c (f ∘ j) = f ∘ plus c j := by
      funext x; simp only [plus, Function.comp]; split_ifs <;> rfl
    have e2 : minus c (f ∘ j) = f ∘ minus c j := by
      funext x; simp only [minus, Function.comp]; split_ifs <;> rfl
    rw [e1, e2] at h1
    have h2 := sum_plus_minus c j (fun l => L fun _ => f l)
    have h3 : (0 : ℝ) ≤ (2 * a : ℕ) := by positivity
    simp only [G]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  obtain ⟨m, hm⟩ := Finite.exists_max G
  -- Among the maximizers, take one with the fewest walls.
  obtain ⟨j, hj, hjw⟩ := (univ.filter fun j => G m ≤ G j).exists_min_image walls
    ⟨m, mem_filter.2 ⟨mem_univ _, le_rfl⟩⟩
  have hjm := (mem_filter.1 hj).2
  have hconst : ∀ x, j (x + 1) = j x := by
    intro x
    by_contra hne
    have hw := reflected_walls_bound (x + 1) j (by
      rw [add_sub_cancel_right]
      exact fun e => hne e.symm)
    have h1 := hG (x + 1) j
    have hp := hm (plus (x + 1) j)
    have hq := hm (minus (x + 1) j)
    have h2 := hjw _ (mem_filter.2 ⟨mem_univ (plus (x + 1) j), by linarith⟩)
    have h3 := hjw _ (mem_filter.2 ⟨mem_univ (minus (x + 1) j), by linarith⟩)
    linarith
  have hc : ∀ x, j x = j 0 := by
    intro x
    have : ∀ k : ℕ, j (k : ZMod (2 * a)) = j 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, hconst, ih]
    rw [← ZMod.natCast_zmod_val x]; exact this _
  have hj0 : G j = 0 := by
    have : f ∘ j = fun _ => f (j 0) := funext fun x => congrArg f (hc x)
    simp only [G, this, hc, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sub_self]
  have := hm id
  have h4 : G id ≤ 0 := by linarith
  simpa [G] using h4

/-- One dimension, multiplicative form, nonnegative weights. -/
private theorem chessboard_one_dim {F : Type*} (Φ : (ZMod (2 * a) → F) → ℝ) (h0 : ∀ f, 0 ≤ Φ f)
    (h : ∀ c f, Φ f ^ 2 ≤ Φ (plus c f) * Φ (minus c f)) (f : ZMod (2 * a) → F) :
    Φ f ^ (2 * a) ≤ ∏ x, Φ (fun _ => f x) := by
  -- Adding ε makes every weight positive, so the additive bound applies to logarithms.
  have key : ∀ ε : ℝ, 0 < ε → (Φ f + ε) ^ (2 * a) ≤ ∏ x, (Φ (fun _ => f x) + ε) := by
    intro ε hε
    have hpos : ∀ g, 0 < Φ g + ε := fun g => add_pos_of_nonneg_of_pos (h0 g) hε
    have hL := chessboard_additive (fun g => Real.log (Φ g + ε)) (fun c g => by
      rw [← Real.log_mul (hpos _).ne' (hpos _).ne']
      have : 2 * Real.log (Φ g + ε) = Real.log ((Φ g + ε) ^ 2) := by rw [Real.log_pow]; norm_num
      rw [this]
      refine Real.log_le_log (pow_pos (hpos g) 2) ?_
      have h1 := h c g
      have h2 : 2 * Φ g ≤ Φ (plus c g) + Φ (minus c g) := by
        have hs : (2 * Φ g) ^ 2 ≤ (Φ (plus c g) + Φ (minus c g)) ^ 2 := by
          nlinarith [sq_nonneg (Φ (plus c g) - Φ (minus c g))]
        exact (abs_le_of_sq_le_sq' hs (add_nonneg (h0 _) (h0 _))).2
      nlinarith) f
    rw [← Real.log_prod (fun x _ => (hpos _).ne'), ← Real.log_pow] at hL
    exact (Real.log_le_log_iff (pow_pos (hpos f) _) (prod_pos fun x _ => hpos _)).1 hL
  have hc : Filter.Tendsto (fun ε : ℝ => (Φ f + ε) ^ (2 * a)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Φ f + 0) ^ (2 * a))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hd : Filter.Tendsto (fun ε : ℝ => ∏ x, (Φ (fun _ => f x) + ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∏ x, (Φ (fun _ => f x) + 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simp only [add_zero] at hc hd
  exact le_of_tendsto_of_tendsto hc hd (Filter.eventually_of_mem self_mem_nhdsWithin key)

/-- **Chessboard estimate** on a torus with `2a × 2b` tiles: columns first, then rows. -/
private theorem chessboard_two_dim {b : ℕ} [NeZero b] {F : Type*}
    (Φ : (ZMod (2 * a) → ZMod (2 * b) → F) → ℝ)
    (h0 : ∀ f, 0 ≤ Φ f)
    (hv : ∀ c f, Φ f ^ 2 ≤ Φ (plus c f) * Φ (minus c f))
    (hh : ∀ c f, Φ f ^ 2 ≤ Φ (fun x => plus c (f x)) * Φ (fun x => minus c (f x)))
    (f : ZMod (2 * a) → ZMod (2 * b) → F) :
    Φ f ^ (2 * a * (2 * b)) ≤ ∏ x, ∏ y, Φ (fun _ _ => f x y) := by
  rw [pow_mul]
  calc (Φ f ^ (2 * a)) ^ (2 * b) ≤ (∏ x, Φ (fun _ => f x)) ^ (2 * b) :=
        pow_le_pow_left₀ (pow_nonneg (h0 f) _) (chessboard_one_dim Φ h0 hv f) _
    _ = ∏ x, Φ (fun _ => f x) ^ (2 * b) := (prod_pow _ _ _).symm
    _ ≤ _ := prod_le_prod₀ (fun x _ => pow_nonneg (h0 _) _) fun x _ =>
        chessboard_one_dim (fun g => Φ fun _ => g) (fun g => h0 (fun _ => g))
          (fun c g => hh c fun _ => g) (f x)
end Chessboard

theorem Chessboard.proof : Chessboard.Stmt := by
  intro a b ha hb F Φ h0 hv hh f
  exact Chessboard.chessboard_two_dim Φ h0 hv hh f

end SigmaModel.Bg
