module

public import SigmaModel.Proofs.Step.WindowRetained.Gather
public import SigmaModel.Proofs.Step.WindowRetained.Labels

/-! Restriction of ordered pairs to order two, LowWindowRetainedBound, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

/-- The full order of every label is either two, four or at least six. -/
theorem label_order_cases {G G' : Type} (a : StepLabel G G') :
    a.order = 2 ∨ a.order = 4 ∨ 6 ≤ a.order := by
  cases a with
  | term k o P r =>
    simp only [StepLabel.order]
    rcases kind_order_cases k with h | h | h <;> rw [h] <;> omega
  | _ => simp [StepLabel.order]

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The retained pair sum uses only labels of order two. -/
theorem pair_sum_order_two (L : Finset (StepLabel G G')) (Y : G') (V : Config G' n) :
    let A := L.filter (fun a => a.order = 2)
    (∑ p ∈ L ×ˢ L, pairValue X.selections Y V p) =
      ∑ p ∈ A ×ˢ A, pairValue X.selections Y V p := by
  classical
  dsimp only
  symm
  apply sum_subset (product_subset_product (filter_subset _ _) (filter_subset _ _))
  intro p hp hnot
  obtain ⟨h1, h2⟩ := mem_product.mp hp
  have h : ¬ (p.1.order + p.2.order < 6) := by
    intro hlt
    rcases label_order_cases p.1 with he | he | he <;>
      rcases label_order_cases p.2 with hf | hf | hf
    · exact hnot (mem_product.mpr ⟨mem_filter.mpr ⟨h1, he⟩, mem_filter.mpr ⟨h2, hf⟩⟩)
    all_goals omega
  unfold pairValue
  exact ite_eq_right (fun hc => h hc.1)

/-- The repeated label has the same geometry as its first power. -/
@[expose] def repeatedLabel {G G' : Type} (a : StepLabel G G') : StepLabel G G' :=
  match a with
  | .term k o R _ => .term k o R 1
  | a => a

theorem repeated_label_order {G G' : Type} {a : StepLabel G G'} (ha : a.order = 2) :
    (repeatedLabel a).order = 4 := by
  obtain ⟨k, o, R, rfl, hk⟩ := order_two_label a ha
  simp [repeatedLabel, StepLabel.order, hk]

theorem repeated_label_supp (a : StepLabel G G') :
    X.supp (repeatedLabel a) = X.supp a := by
  cases a <;> rfl

theorem repeated_label_anchor (a : StepLabel G G') (Y : G') :
    X.anchor (repeatedLabel a) Y = X.anchor a Y := by
  cases a <;> rfl

/-- Repetition is injective when restricted to first powers of order two. -/
theorem repeated_label_inj {G G' : Type} {a b : StepLabel G G'}
    (ha : a.order = 2) (hb : b.order = 2) (h : repeatedLabel a = repeatedLabel b) : a = b := by
  obtain ⟨ka, oa, Ra, rfl, _⟩ := order_two_label a ha
  obtain ⟨kb, ob, Rb, rfl, _⟩ := order_two_label b hb
  simpa [repeatedLabel] using h

end SigmaModel.WindowRetained


