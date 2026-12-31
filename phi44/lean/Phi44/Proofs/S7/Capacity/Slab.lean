module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting lattice sites in a thin slab

The rectangle count in the proof of Proposition 7.7, paper lines 1143–1147.
-/

public section

open Finset

namespace Phi44.Proofs

/-- The rectangle `∏ [lo α, hi α)` of coordinates in `ℕ⁴`. -/
@[expose] def capacityRectangle (lo hi : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun α => Ico (lo α) (hi α)

theorem capacity_rectangle_card (lo hi : Fin 4 → ℕ) :
    (capacityRectangle lo hi).card = ∏ α, (hi α - lo α) := by
  simp only [capacityRectangle, Fintype.card_piFinset, Nat.card_Ico]

theorem capacity_mem_rectangle {lo hi p : Fin 4 → ℕ} :
    p ∈ capacityRectangle lo hi ↔ ∀ α, lo α ≤ p α ∧ p α < hi α := by
  simp only [capacityRectangle, Fintype.mem_piFinset, mem_Ico]

/-- A natural set whose elements are pairwise within `L` of each other has at most `L + 1`
elements. -/
private theorem card_le_of_diameter (T : Finset ℕ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ s ∈ T, ∀ t ∈ T, (s : ℝ) - t < L) : (T.card : ℝ) ≤ L + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simpa using by linarith
  have hsub : T ⊆ Icc (T.min' hT) (T.max' hT) := fun t ht =>
    mem_Icc.mpr ⟨T.min'_le t ht, T.le_max' t ht⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hd := h _ (T.max'_mem hT) _ (T.min'_mem hT)
  have : (T.card : ℝ) ≤ ((T.max' hT + 1 - T.min' hT : ℕ) : ℝ) := by exact_mod_cast hc
  have hle : T.min' hT ≤ T.max' hT := T.min'_le _ (T.max'_mem hT)
  rw [Nat.cast_sub (by omega)] at this
  push_cast at this
  linarith

/-- The sites of a rectangle (all sides at least `R`) where an affine function of slope `a` is
smaller than `A |a|` form a thin slab: a fraction at most `(4A+1)/R`. -/
theorem capacity_slab_card_le {lo hi : Fin 4 → ℕ} {R : ℕ} (hR : 0 < R)
    (hlen : ∀ α, R ≤ hi α - lo α) {A : ℝ} (hA : 0 ≤ A) (a : Fin 4 → ℝ) (β : ℝ) :
    (((capacityRectangle lo hi).filter fun p =>
        |β + ∑ α, a α * (p α : ℝ)| < A * Real.sqrt (∑ α, a α ^ 2)).card : ℝ) * R ≤
      (4 * A + 1) * (capacityRectangle lo hi).card := by
  set N := Real.sqrt (∑ α, a α ^ 2) with hN
  set bad := (capacityRectangle lo hi).filter fun p => |β + ∑ α, a α * (p α : ℝ)| < A * N with hbad
  have hcard0 : (0 : ℝ) ≤ (capacityRectangle lo hi).card := Nat.cast_nonneg _
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  rcases (Real.sqrt_nonneg (∑ α, a α ^ 2)).eq_or_lt with h0 | hNpos
  · have : bad = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      have := (mem_filter.mp hp).2
      have hN0 : N = 0 := by rw [hN]; exact h0.symm
      rw [hN0, mul_zero] at this
      exact absurd this (not_lt.mpr (abs_nonneg _))
    rw [this]
    simp only [card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun α => |a α|) ⟨0, mem_univ _⟩
  have hjmax (α) : |a α| ≤ |a j| := hj α (mem_univ _)
  have hN2 : N ≤ 2 * |a j| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : ∑ α, a α ^ 2 ≤ ∑ _α : Fin 4, a j ^ 2 :=
      sum_le_sum fun α _ => by
        rw [← sq_abs (a α), ← sq_abs (a j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hjmax α) 2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
    have h4 : (2 * |a j|) ^ 2 = 4 * a j ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    rw [h4]
    exact this
  have hajpos : 0 < |a j| := by linarith only [hN2, hNpos]
  -- the fibres of `p ↦ update p j (lo j)`
  let g : (Fin 4 → ℕ) → (Fin 4 → ℕ) := fun p => Function.update p j (lo j)
  let t' : Finset (Fin 4 → ℕ) :=
    Fintype.piFinset fun α => if α = j then {lo j} else Ico (lo α) (hi α)
  have hlenj : lo j < hi j := by have := hlen j; omega
  have hmaps : ∀ p ∈ bad, g p ∈ t' := by
    intro p hp
    have hp := (capacity_mem_rectangle.mp (mem_filter.mp hp).1)
    rw [Fintype.mem_piFinset]
    intro α
    by_cases hα : α = j
    · subst hα; simp [g]
    · simp only [hα, ite_false, g, Function.update_of_ne hα, mem_Ico]
      exact hp α
  have hfib : ∀ y ∈ t', (bad.filter fun p => g p = y).card ≤ ⌊4 * A⌋₊ + 1 := by
    intro y _
    set F := bad.filter fun p => g p = y
    have hinj : Set.InjOn (fun p : Fin 4 → ℕ => p j) F := by
      intro p hp p' hp' he
      have hp := (mem_filter.mp hp).2
      have hp' := (mem_filter.mp hp').2
      funext α
      by_cases hα : α = j
      · subst hα; exact he
      · have h1 := congrFun hp α
        have h2 := congrFun hp' α
        simp only [g, Function.update_of_ne hα] at h1 h2
        rw [h1, h2]
    rw [← card_image_of_injOn hinj]
    have hdiff : ∀ p ∈ F, ∀ p' ∈ F, (β + ∑ α, a α * (p α : ℝ)) - (β + ∑ α, a α * (p' α : ℝ)) =
        a j * ((p j : ℝ) - p' j) := by
      intro p hp p' hp'
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hp').2
      have hsum : ∑ α, a α * (p α : ℝ) - ∑ α, a α * (p' α : ℝ) = a j * ((p j : ℝ) - p' j) := by
        rw [← sum_sub_distrib]
        rw [sum_eq_single j]
        · ring
        · intro α _ hα
          have e1 := congrFun h1 α
          have e2 := congrFun h2 α
          simp only [g, Function.update_of_ne hα] at e1 e2
          rw [e1.trans e2.symm]
          ring
        · exact fun h => absurd (mem_univ j) h
      linarith only [hsum]
    have hq : ∀ p ∈ F, ∀ p' ∈ F, ((p j : ℕ) : ℝ) - p' j < 4 * A := by
      intro p hp p' hp'
      have hb1 := (mem_filter.mp (mem_filter.mp hp).1).2
      have hb2 := (mem_filter.mp (mem_filter.mp hp').1).2
      have hd := hdiff p hp p' hp'
      have habs : |a j| * |(p j : ℝ) - p' j| < 2 * A * N := by
        rw [← abs_mul, ← hd]
        calc _ ≤ |β + ∑ α, a α * (p α : ℝ)| + |β + ∑ α, a α * (p' α : ℝ)| := abs_sub _ _
          _ < A * N + A * N := add_lt_add hb1 hb2
          _ = _ := by ring
      have h2 : |a j| * |(p j : ℝ) - p' j| < |a j| * (4 * A) := by
        refine habs.trans_le ?_
        nlinarith only [hN2, hA]
      have := lt_of_mul_lt_mul_left h2 hajpos.le
      exact (le_abs_self _).trans_lt this
    have hT := card_le_of_diameter (F.image fun p => p j) (L := 4 * A) (by positivity)
      (by
        intro s hs t ht
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
        obtain ⟨p', hp', rfl⟩ := mem_image.mp ht
        exact hq p hp p' hp')
    have h1 : (F.image fun p => p j).card ≤ ⌊4 * A + 1⌋₊ := Nat.le_floor hT
    rwa [Nat.floor_add_one (by positivity)] at h1
  have hbound := card_le_mul_card_image_of_maps_to hmaps (⌊4 * A⌋₊ + 1) hfib
  -- the cardinality of the target and of the rectangle
  have ht'card : (t'.card : ℝ) * (hi j - lo j : ℕ) = (capacityRectangle lo hi).card := by
    rw [capacity_rectangle_card]
    simp only [t', Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ
      (fun α => (hi α - lo α)) (mem_univ j)]
    simp only [ite_true, card_singleton, one_mul, Nat.cast_mul]
    rw [mul_comm]
    congr 2
    refine prod_congr rfl fun α hα => ?_
    simp only [ne_of_mem_erase hα, ↓reduceIte, Nat.card_Ico]
  have hfl : ((⌊4 * A⌋₊ : ℝ) + 1) ≤ 4 * A + 1 := by
    linarith only [Nat.floor_le (by positivity : 0 ≤ 4 * A)]
  have hbR : (R : ℝ) ≤ (hi j - lo j : ℕ) := by exact_mod_cast hlen j
  have h0 : (0 : ℝ) ≤ t'.card := Nat.cast_nonneg _
  have hbd : (bad.card : ℝ) ≤ ((⌊4 * A⌋₊ : ℝ) + 1) * t'.card := by exact_mod_cast hbound
  calc (bad.card : ℝ) * R ≤ (((⌊4 * A⌋₊ : ℝ) + 1) * t'.card) * R := by gcongr
    _ ≤ ((4 * A + 1) * t'.card) * (hi j - lo j : ℕ) := by gcongr
    _ = _ := by rw [mul_assoc, ht'card]

end Phi44.Proofs
