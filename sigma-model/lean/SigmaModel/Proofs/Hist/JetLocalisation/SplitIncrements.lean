module

public import SigmaModel.Proofs.Hist.JetLocalisation.SplitInsertions

/-! Matched inverse maps and energy increments for two separated insertion families, P2:L2280. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryJetInsertion HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {E : Set d.Word} {I : Fin m → X ⊕ Y} {γ : d.Collection} {A D T V : Finset (Fin m)}
  {P₁ : Finpartition T} {P₂ : Finpartition V} {g : P₁.parts → d.Word} {f : P₂.parts → d.Word}

omit [DecidableEq X] [DecidableEq Y] in
theorem SplitInsertions.slot_matches
    (B : SplitInsertions d E r M s I A D γ P₁ P₂ g f)
    (H : SplitDomain d C P c₀ cPath M s I A D γ) (hr : r ∈ d.chart) :
    let η := shortCollection d E r M s I γ
    let η₁ := sideCollection d E r M s I A γ
    let η₂ := sideCollection d E r M s I D γ
    let ξ := insertMany d g η
    let ζ := insertMany d f ξ
    let ξ₁ := insertMany d g η₁
    let ξ₂ := insertMany d f η₂
    (∀ x ∈ Compact.neighbourhood (jetSites d I A) (3 * s), ∀ j,
      slotMoves d x (η j) = slotMoves d x (η₁ j) ∧
      slotMoves d x (ξ j) = slotMoves d x (ξ₁ j) ∧
      slotMoves d x (ζ j) = slotMoves d x (ξ₁ j)) ∧
    (∀ x ∈ Compact.neighbourhood (jetSites d I D) (3 * s), ∀ j,
      slotMoves d x (ξ j) = slotMoves d x (η₂ j) ∧
      slotMoves d x (ζ j) = slotMoves d x (ξ₂ j)) := by
  let η := shortCollection d E r M s I γ
  let η₁ := sideCollection d E r M s I A γ
  let η₂ := sideCollection d E r M s I D γ
  let ξ := insertMany d g η
  have hη := (active_shortCollection E M s I hr H.valid).2.1
  have hξ := (insertMany_fixed H.rules g η hη B.first Finset.univ
    (fun _ => Finset.subset_univ _)).1
  obtain ⟨l, hl, hlf⟩ := exists_slots_of_allowed g hη B.first
  obtain ⟨k, hk, hkf⟩ := exists_slots_of_allowed f hξ B.second
  have hsep' : 10 * s ≤ setDistance (jetSites d I D) (jetSites d I A) :=
    setDistance_comm ▸ H.separation
  constructor
  · intro x hx j
    have h₀ : ∀ k, slotMoves d x (η k) = slotMoves d x (η₁ k) :=
      shortCollection_left_slotMoves H.rules H.size H.scale H.cover H.separation H.valid hx
    have h₁ := insertMany_slotMoves_congr g x h₀ j
    have h₂ := insertMany_slotMoves_eq_of_miss H.rules f (fun i => (B.second.1 i).1)
      ξ k hk hkf x (fun i hh => Finset.disjoint_left.mp
        (neighbourhood_disjoint_shortSites H.scale H.separation) hx (B.rightSites i hh)) j
    exact ⟨h₀ j, h₁, h₂.trans h₁⟩
  · intro x hx j
    have h₀ : ∀ k, slotMoves d x (η k) = slotMoves d x (η₂ k) :=
      shortCollection_left_slotMoves H.rules H.size H.scale
        (Finset.union_comm A D ▸ H.cover) hsep' H.valid hx
    have h₁ := insertMany_slotMoves_eq_of_miss H.rules g (fun i => (B.first.1 i).1)
      η l hl hlf x (fun i hh => Finset.disjoint_left.mp
        (neighbourhood_disjoint_shortSites H.scale hsep') hx (B.leftSites i hh))
    have h' (j : J) := (h₁ j).trans (h₀ j)
    exact ⟨h' j, insertMany_slotMoves_congr f x h' j⟩

theorem SplitInsertions.increment_estimate
    (B : SplitInsertions d E r M s I A D γ P₁ P₂ g f)
    (H : SplitDomain d C P c₀ cPath M s I A D γ)
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r) (hs : sStar ≤ s) :
    let η := shortCollection d E r M s I γ
    let η₁ := sideCollection d E r M s I A γ
    let η₂ := sideCollection d E r M s I D γ
    let ζ := insertMany d f (insertMany d g η)
    let ξ₁ := insertMany d g η₁
    let ξ₂ := insertMany d f η₂
    |(d.exponent r ζ - d.exponent r η) -
      ((d.exponent r ξ₁ - d.exponent r η₁) + (d.exponent r ξ₂ - d.exponent r η₂))| ≤
        2 * (C * d.b ^ (P + 1) *
          (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card) * Real.exp (-α * s) := by
  let η := shortCollection d E r M s I γ
  let η₁ := sideCollection d E r M s I A γ
  let η₂ := sideCollection d E r M s I D γ
  let ξ := insertMany d g η
  let ζ := insertMany d f ξ
  let ξ₁ := insertMany d g η₁
  let ξ₂ := insertMany d f η₂
  let R₁ := Compact.neighbourhood (jetSites d I A) (s / 8)
  let R₂ := Compact.neighbourhood (jetSites d I D) (s / 8)
  let R₀ := Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)
  have hη : ShortInserted d r M s η := shortCollection_shortInserted hp H.valid I
  have hη₁ : ShortInserted d r M s η₁ :=
    shortCollection_shortInserted hp H.valid (I ∘ A.orderEmbOfFin rfl)
  have hη₂ : ShortInserted d r M s η₂ :=
    shortCollection_shortInserted hp H.valid (I ∘ D.orderEmbOfFin rfl)
  have hξ := hη.insertMany hp g B.first
  have hζ := hξ.insertMany hp f B.second
  have hξ₁ := hη₁.insertMany hp g B.left
  have hξ₂ := hη₂.insertMany hp f B.right
  have hb := zero_le_one.trans hp.rules.positive.2.1
  have hC := zero_le_one.trans hp.rules.positive.1
  have hmove₁ (i : P₁.parts) : (g i).moving ⊆ R₁ :=
    (moving_subset_sites hp.rules.locality _ (B.first.1 i).1).trans (B.leftSites i)
  have hmove₂ (i : P₂.parts) : (f i).moving ⊆ R₂ :=
    (moving_subset_sites hp.rules.locality _ (B.second.1 i).1).trans (B.rightSites i)
  obtain ⟨hm₁, hm₂⟩ := B.slot_matches H hp.base
  have hnear (S : Finset (Fin m)) :
      Compact.neighbourhood (Compact.neighbourhood (jetSites d I S) (s / 8)) s ⊆
        Compact.neighbourhood (jetSites d I S) (3 * s) :=
    (HistLog.neighbourhood_neighbourhood _ _ _).trans
      (neighbourhood_mono_radius (by omega))
  have ha₁ := exponent_increment_sub_le hb hp.incoming R₁ s hs η ξ η₁ ξ₁
    hη.chart hξ.chart hη₁.chart hξ₁.chart
    (insertMany_fixed hp.rules g η hη.valid B.first R₁ hmove₁).2.2
    (insertMany_fixed hp.rules g η₁ hη₁.valid B.left R₁ hmove₁).2.2
    (undo_agree_of_slotMoves hp.rules (fun _ _ => rfl) fun o ho j => (hm₁ o (hnear A ho) j).1)
    (undo_agree_of_slotMoves hp.rules (fun _ _ => rfl) fun o ho j => (hm₁ o (hnear A ho) j).2.1)
  have ha₂ := exponent_increment_sub_le hb hp.incoming R₂ s hs ξ ζ η₂ ξ₂
    hξ.chart hζ.chart hη₂.chart hξ₂.chart
    (insertMany_fixed hp.rules f ξ hξ.valid B.second R₂ hmove₂).2.2
    (insertMany_fixed hp.rules f η₂ hη₂.valid B.right R₂ hmove₂).2.2
    (undo_agree_of_slotMoves hp.rules (fun _ _ => rfl) fun o ho j => (hm₂ o (hnear D ho) j).1)
    (undo_agree_of_slotMoves hp.rules (fun _ _ => rfl) fun o ho j => (hm₂ o (hnear D ho) j).2)
  have hcard (S : Finset (Fin m)) :
      ((Compact.neighbourhood (jetSites d I S) (s / 8)).card : ℝ) ≤ R₀.card := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨y, hy, hd⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y,
      Finset.image_subset_image (Finset.subset_univ _) hy, hd⟩
  change |(d.exponent r ζ - d.exponent r η) -
      ((d.exponent r ξ₁ - d.exponent r η₁) + (d.exponent r ξ₂ - d.exponent r η₂))| ≤ _
  rw [show (d.exponent r ζ - d.exponent r η) -
      ((d.exponent r ξ₁ - d.exponent r η₁) + (d.exponent r ξ₂ - d.exponent r η₂)) =
      ((d.exponent r ξ - d.exponent r η) - (d.exponent r ξ₁ - d.exponent r η₁)) +
      ((d.exponent r ζ - d.exponent r ξ) - (d.exponent r ξ₂ - d.exponent r η₂)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ha₁ ha₂).trans ?_)
  have h (S : Finset (Fin m)) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcard S) (mul_nonneg hC (pow_nonneg hb (P + 1))))
    (Real.exp_nonneg (-α * s))
  exact (add_le_add (h A) (h D)).trans_eq (by ring)

end SigmaModel.HistoryJetLocalisation
