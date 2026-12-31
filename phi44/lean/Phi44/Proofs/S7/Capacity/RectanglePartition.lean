module

public import Phi44.Proofs.S7.Capacity.Slab
import Mathlib.Tactic.Ring

/-!
# Partition into rectangular cells

Paper line 1135. Split each coordinate interval into intervals
with lengths between the prescribed size and twice that size.
-/

open Finset

namespace Phi44.Proofs

/-- A partition of `[0, b)` into intervals `[lo t, hi t)`, `t < q`, of lengths in `[R, 2R]`. -/
public theorem capacity_exists_partition {R b : ℕ} (hR : 0 < R) (hRb : R ≤ b) :
    ∃ (q : ℕ) (lo hi σ : ℕ → ℕ), 0 < q ∧
      (∀ t < q, lo t < hi t ∧ R ≤ hi t - lo t ∧ hi t - lo t ≤ 2 * R) ∧
      (∀ x < b, σ x < q ∧ lo (σ x) ≤ x ∧ x < hi (σ x)) ∧
      (∀ t < q, ∀ x, lo t ≤ x → x < hi t → x < b ∧ σ x = t) := by
  set q := b / R with hqdef
  have hq1 : 1 ≤ q := Nat.div_pos hRb hR
  have hqb : q * R ≤ b := Nat.div_mul_le_self b R
  have hbq : b < q * R + R := by
    have := Nat.lt_mul_div_succ b hR
    rw [mul_comm] at this
    rwa [add_mul, one_mul] at this
  have e : ∀ t, (t + 1) * R = t * R + R := fun t => by ring
  refine ⟨q, fun t => t * R, fun t => if t + 1 = q then b else (t + 1) * R,
    fun x => min (x / R) (q - 1), by omega, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h : t + 1 = q
    · have e1 : q * R = t * R + R := by rw [← h]; exact e t
      simp only [h, ite_true]
      refine ⟨by omega, by omega, by omega⟩
    · simp only [h, ite_false]
      rw [e t]
      refine ⟨by omega, by omega, by omega⟩
  · intro x hx
    dsimp only
    have hs : min (x / R) (q - 1) ≤ x / R := min_le_left _ _
    have hs2 : min (x / R) (q - 1) ≤ q - 1 := min_le_right _ _
    refine ⟨by omega, ?_, ?_⟩
    · exact (Nat.mul_le_mul_right R hs).trans (Nat.div_mul_le_self x R)
    · by_cases h : min (x / R) (q - 1) + 1 = q
      · simp only [h, ite_true]; exact hx
      · simp only [h, ite_false]
        have hm : min (x / R) (q - 1) = x / R := by omega
        rw [hm]
        have := Nat.lt_mul_div_succ x hR
        rw [mul_comm] at this
        exact this
  · intro t ht x hx1 hx2
    dsimp only at hx1 hx2 ⊢
    have hle : ∀ s, s + 1 < q → (s + 1) * R ≤ b := fun s hs =>
      ((Nat.mul_le_mul_right R (by omega : s + 1 ≤ q)).trans hqb)
    by_cases h : t + 1 = q
    · simp only [h, ite_true] at hx2
      refine ⟨hx2, ?_⟩
      have : t ≤ x / R := (Nat.le_div_iff_mul_le hR).mpr hx1
      omega
    · simp only [h, ite_false] at hx2
      refine ⟨hx2.trans_le (hle t (by omega)), ?_⟩
      have h1 : t ≤ x / R := (Nat.le_div_iff_mul_le hR).mpr hx1
      have h2 : x / R < t + 1 := (Nat.div_lt_iff_lt_mul hR).mpr hx2
      omega

/-- The sum over the cube `[0, b)⁴` splits over the rectangles of a product partition. -/
public theorem capacity_sum_rectangle_partition {q b : ℕ} {lo hi σ : ℕ → ℕ}
    (hσ : ∀ x < b, σ x < q ∧ lo (σ x) ≤ x ∧ x < hi (σ x))
    (hfib : ∀ t < q, ∀ x, lo t ≤ x → x < hi t → x < b ∧ σ x = t)
    (H : (Fin 4 → ℕ) → ℝ) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => range b), H p =
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin 4 => range q),
        ∑ p ∈ capacityRectangle (fun α => lo (τ α)) (fun α => hi (τ α)), H p := by
  rw [← sum_fiberwise_of_maps_to (s := Fintype.piFinset (fun _ : Fin 4 => range b))
    (t := Fintype.piFinset (fun _ : Fin 4 => range q)) (g := fun p α => σ (p α)) ?_ H]
  · refine sum_congr rfl fun τ hτ => sum_congr ?_ fun _ _ => rfl
    have hτ' := Fintype.mem_piFinset.mp hτ
    ext p
    simp only [mem_filter, Fintype.mem_piFinset, mem_range, capacity_mem_rectangle]
    constructor
    · rintro ⟨hp, rfl⟩ α
      exact (hσ (p α) (hp α)).2
    · intro hp
      have h2 := fun α => hfib (τ α) (mem_range.mp (hτ' α)) (p α) (hp α).1 (hp α).2
      exact ⟨fun α => (h2 α).1, funext fun α => (h2 α).2⟩
  · intro p hp
    simp only [Fintype.mem_piFinset, mem_range] at hp ⊢
    exact fun α => (hσ (p α) (hp α)).1

end Phi44.Proofs
