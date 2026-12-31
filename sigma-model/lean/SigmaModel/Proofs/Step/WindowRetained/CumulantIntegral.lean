module

public import SigmaModel.Proofs.Step.WindowRetained.Gather
public import SigmaModel.Proofs.Step.WindowRetained.Labels
public import SigmaModel.Proofs.Step.WindowRetained.Unmarked

/-! Ordinary selections in one Gaussian region, LowWindowRetainedBound, L2012–L2026. -/

public section

namespace SigmaModel.WindowRetained

open MeasureTheory Classical Finset Bg.Polymer

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- Data for transporting every selection in a tested gather region to the same Gaussian
law. The weight identity is the pointwise conclusion of RegionFree. -/
structure CommonRegion (P B : Finset G') (V : Config G' n) : Prop where
  positive_dim : 0 < n
  subset : P ⊆ B
  short : ∀ f ∈ X.T'.bondsIn P, ‖X.T'.diff V f‖ < 4 * X.u'
  weight : ∀ C, X.ValidSel C → supportUnion X.supp C ⊆ B →
    X.weightIn B C V = X.selections.weight C V

namespace CommonRegion

variable {X} {P B : Finset G'} {V : Config G' n} (h : CommonRegion X P B V)

include h in
private theorem good {C : Finset (StepLabel G G')} (hC : ∀ a ∈ C, X.supp a ⊆ P) :
    X.GoodOutput C V := by
  intro a ha f hf _
  apply h.short f
  simp only [Periods.bondsIn, mem_filter, mem_product] at hf ⊢
  exact ⟨⟨hC a ha hf.1.1, hf.1.2⟩, hC a ha hf.2⟩

include h in
private theorem support_subset {C : Finset (StepLabel G G')} (hC : ∀ a ∈ C, X.supp a ⊆ P) :
    supportUnion X.supp C ⊆ B := by
  intro y hy
  obtain ⟨a, ha, hy⟩ := mem_biUnion.mp hy
  exact h.subset (hC a ha hy)

include h in
/-- Transport one exponent factor to the common Gaussian measure. -/
theorem single (k : TermKind) (o : G') (R : Finset G') (r : Fin 3)
    (hs : X.supp (.term k o R r) ⊆ P) :
    X.selections.weight {StepLabel.term k o R r} V =
      ∫ z, X.factor (X.calmState B V z) (.term k o R r) ∂X.noise n B ∅ := by
  let a : StepLabel G G' := .term k o R r
  have hb := (base_term_single X k o R r).2.1
  have hC : ∀ l ∈ ({a} : Finset _), X.supp l ⊆ P := by
    intro l hl
    rwa [mem_singleton.mp hl]
  rw [← h.weight {a} hb (h.support_subset hC)]
  rw [weight_unmarked X B {a} V h.positive_dim (by simp [a, StepOn.patternOf, StepLabel.marks])
    (h.good hC)]
  simp only [prod_singleton]
  rfl

include h in
/-- Two distinct first powers in an overlapping selection have a joint moment in that law. -/
theorem pair (k k' : TermKind) (o o' : G') (R R' : Finset G')
    (hne : (StepLabel.term k o R 0 : StepLabel G G') ≠ .term k' o' R' 0)
    (ha : X.supp (.term k o R 0) ⊆ P) (hb : X.supp (.term k' o' R' 0) ⊆ P)
    (hover : ¬ Disjoint (X.supp (.term k o R 0)) (X.supp (.term k' o' R' 0))) :
    X.selections.weight {StepLabel.term k o R 0, StepLabel.term k' o' R' 0} V =
      ∫ z, X.factor (X.calmState B V z) (.term k o R 0) *
        X.factor (X.calmState B V z) (.term k' o' R' 0) ∂X.noise n B ∅ := by
  let a : StepLabel G G' := .term k o R 0
  let b : StepLabel G G' := .term k' o' R' 0
  have hv := (base_term_pair X k k' o o' R R' hover).2.1
  have hC : ∀ l ∈ ({a, b} : Finset _), X.supp l ⊆ P := by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact ha
    · rwa [mem_singleton.mp hl]
  rw [← h.weight {a, b} hv (h.support_subset hC)]
  rw [weight_unmarked X B {a, b} V h.positive_dim
    (by simp [a, b, StepOn.patternOf, StepLabel.marks]) (h.good hC)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change (∏ l ∈ {a, b}, X.factor (X.calmState B V z) l) = _
    rw [prod_pair (show a ≠ b from hne)]

include h in
/-- The ordered-pair summand as a joint Gaussian moment minus separate means,
with the repeated joint moment omitted at this stage. -/
theorem pair_value (Y : G') (a b : StepLabel G G') (ha : a.order = 2) (hb : b.order = 2)
    (hsa : X.supp a ⊆ P) (hsb : X.supp b ⊆ P) :
    pairValue X.selections Y V (a,b) =
      if ¬ Disjoint (X.supp a) (X.supp b) then
        (((X.anchor a Y + X.anchor b Y) / 2 : ℝ) : 𝕜) *
        ((if a ≠ b then
          ∫ z, X.factor (X.calmState B V z) a * X.factor (X.calmState B V z) b
            ∂X.noise n B ∅
        else 0) -
        (∫ z, X.factor (X.calmState B V z) a ∂X.noise n B ∅) *
        (∫ z, X.factor (X.calmState B V z) b ∂X.noise n B ∅))
      else 0 := by
  classical
  obtain ⟨k, o, R, rfl, _⟩ := order_two_label a ha
  obtain ⟨k', o', R', rfl, _⟩ := order_two_label b hb
  have ho : X.selections.order (.term k o R 0) + X.selections.order (.term k' o' R' 0) < 6 :=
    by
      change (StepLabel.term k o R 0 : StepLabel G G').order +
        (StepLabel.term k' o' R' 0 : StepLabel G G').order < 6
      omega
  unfold pairValue
  by_cases hd : Disjoint (X.supp (.term k o R 0)) (X.supp (.term k' o' R' 0))
  · rw [ite_eq_right (fun h => h.2 hd), ite_eq_right (not_not.mpr hd)]
  · have hbase := base_term_pair X k k' o o' R R' hd
    rw [ite_eq_left ⟨ho, hd⟩, ite_eq_left hd]
    simp only [hbase, base_term_single X k o R 0, base_term_single X k' o' R' 0,
      and_true, ite_true]
    rw [h.single k o R 0 hsa, h.single k' o' R' 0 hsb]
    by_cases he : (StepLabel.term k o R 0 : StepLabel G G') =
        StepLabel.term k' o' R' 0
    · simp [he, StepOn.selections]
    · rw [h.pair k k' o o' R R' he hsa hsb hd]
      rfl

end CommonRegion

end SigmaModel.WindowRetained


