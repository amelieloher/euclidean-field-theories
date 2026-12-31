module

public import SigmaModel.Proofs.Step.WindowRetained.PairLabels

/-! First powers and repetitions of the retained exponent list, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Finset Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The first power of a retained ordinary exponent, excluding the separately moved
old smooth term. -/
@[expose] def IsOrdinaryFirst {G G' : Type} (a : StepLabel G G') : Prop :=
  ∃ k o P, a = .term k o P 0 ∧ k ≠ .smooth

/-- The retained repeated labels are exactly the second powers of order-two exponents. -/
theorem repeated_image_iff (P : Finset G') (L : Finset (StepLabel G G'))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P)
    (a : StepLabel G G') (ha : a ∈ L) :
    a ∈ (L.filter (fun l => l.order = 2)).image repeatedLabel ↔
      ∃ k o R, a = .term k o R 1 ∧ k.order = 2 := by
  classical
  constructor
  · rintro h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    obtain ⟨k,o,R,rfl,hk⟩ := order_two_label b (mem_filter.mp hb).2
    exact ⟨k,o,R,rfl,hk⟩
  · rintro ⟨k,o,R,rfl,hk⟩
    let b : StepLabel G G' := .term k o R 0
    have ho : b.order = 2 := by simp [b, StepLabel.order, hk]
    have hs : X.supp b ⊆ P := ((hL _).mp ha).2
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨(hL b).mpr ⟨by omega, hs⟩, ho⟩, rfl⟩

/-- Smooth singleton removal leaves the ordinary first powers and exactly one second power
for each retained exponent of order two. -/
theorem single_split (P : Finset G') (L : Finset (StepLabel G G'))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P)
    (Y : G') (V : Config G' n) :
    let A := L.filter (fun a => a.order = 2)
    let F := L.filter IsOrdinaryFirst
    (∑ a ∈ L, if ∃ R, a = .term .smooth Y R 0 then 0 else
      singleValue X.selections Y V a) =
      (∑ a ∈ F, singleValue X.selections Y V a) +
        ∑ a ∈ A, singleValue X.selections Y V (repeatedLabel a) := by
  classical
  dsimp only
  let A := L.filter (fun a => a.order = 2)
  let D := A.image repeatedLabel
  have hD : D ⊆ L := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    have ho := repeated_label_order (mem_filter.mp hb).2
    exact (hL _).mpr ⟨by omega, repeated_label_supp X b ▸ ((hL b).mp (mem_filter.mp hb).1).2⟩
  have hsplit (a : StepLabel G G') (ha : a ∈ L) :
      (if ∃ R, a = .term .smooth Y R 0 then 0 else singleValue X.selections Y V a) =
        (if IsOrdinaryFirst a then singleValue X.selections Y V a else 0) +
        (if a ∈ D then singleValue X.selections Y V a else 0) := by
    have ho := (hL a).mp ha |>.1
    simp only [show a ∈ D ↔ ∃ k o R, a = .term k o R 1 ∧ k.order = 2 from
      repeated_image_iff X P L hL a ha]
    cases a with
    | term k o R r =>
      fin_cases r
      · by_cases hk : k = .smooth
        · subst k
          by_cases he : o = Y
          · subst o
            simp [IsOrdinaryFirst]
          · simp [IsOrdinaryFirst, singleValue, StepOn.selections, StepOn.anchor, he]
        · simp [IsOrdinaryFirst, hk]
      · have hk : k.order = 2 := by
          simp only [StepLabel.order] at ho
          rcases kind_order_cases k with h | h | h <;> omega
        simp [IsOrdinaryFirst, hk]
      · simp only [StepLabel.order] at ho
        rcases kind_order_cases k with h | h | h <;> omega
    | _ => simp [StepLabel.order] at ho
  simp_rw [Finset.sum_congr rfl hsplit, sum_add_distrib, ← sum_filter]
  rw [show L.filter (fun a => a ∈ D) = D from filter_mem_eq_inter.trans
    (inter_eq_right.mpr hD)]
  rw [sum_image (fun a ha b hb h => repeated_label_inj (mem_filter.mp ha).2
    (mem_filter.mp hb).2 h)]

end SigmaModel.WindowRetained
