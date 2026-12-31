module

public import SigmaModel.Defs.Join.Lattice

/-!
# Box bounds for JoinCrudePath and JoinAnnulusTransfer
(L4, P2:L4070–4074, L4370–4372). The image definition also permits wrapped boxes.
-/

public section

namespace SigmaModel.JoinPathCalculus

open Compact

/-- The image of the coordinate square has at most as many sites as the square. -/
theorem ball_card_le {p : ℕ} (o : Site p p) (r : ℕ) :
    (ball o r).card ≤ (2 * r + 1) ^ 2 := by
  unfold ball square
  exact Finset.card_image_le.trans (by simp [pow_two])

/-- A site in a smaller box and each of its four neighbours belong to a strictly
larger box, without any period restriction. -/
theorem ball_neighbours {p : ℕ} (o : Site p p) {l a : ℕ} (hla : l < a)
    {x : Site p p} (hx : x ∈ ball o l) (i : Fin 2) :
    x ∈ ball o a ∧ x + step p p i ∈ ball o a ∧ x - step p p i ∈ ball o a := by
  simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists] at hx ⊢
  obtain ⟨u, v, ⟨hu, hv⟩, rfl⟩ := hx
  have h : l ≤ a := hla.le
  have hl : 1 ≤ a - l := by omega
  refine ⟨⟨u + (a - l), v + (a - l), ⟨by omega, by omega⟩, ?_⟩, ?_, ?_⟩
  · ext <;> simp [Nat.cast_sub h] <;> ring
  · fin_cases i
    · refine ⟨u + (a - l) + 1, v + (a - l), ⟨by omega, by omega⟩, ?_⟩
      ext <;> simp [step, Nat.cast_sub h] <;> ring
    · refine ⟨u + (a - l), v + (a - l) + 1, ⟨by omega, by omega⟩, ?_⟩
      ext <;> simp [step, Nat.cast_sub h] <;> ring
  · fin_cases i
    · refine ⟨u + (a - l) - 1, v + (a - l), ⟨by omega, by omega⟩, ?_⟩
      ext <;> simp [step, Nat.cast_sub h,
        Nat.cast_sub (show 1 ≤ u + (a - l) by omega)] <;> ring
    · refine ⟨u + (a - l), v + (a - l) - 1, ⟨by omega, by omega⟩, ?_⟩
      ext <;> simp [step, Nat.cast_sub h,
        Nat.cast_sub (show 1 ≤ v + (a - l) by omega)] <;> ring

end SigmaModel.JoinPathCalculus
