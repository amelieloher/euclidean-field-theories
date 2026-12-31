module

public import SigmaModel.Statements.Exp.Weights

/-! The pattern of an unmarked-output selection in SelectionIntegralBase, L1485 and L1662. -/

public section

namespace SigmaModel.IntegralBase

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G')

theorem base_no_output {C : Finset (StepLabel G G')} (hC : X.selections.IsBase C) :
    ¬ hasOutput (StepOn.patternOf C) := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨l, hl, hlf⟩ := Finset.mem_biUnion.mp hf
  have hlf' : l = StepLabel.outMark f := by
    cases l <;> simp_all [StepLabel.marks]
  subst l
  have hfo : f ∈ X.selections.outsOf C := Finset.mem_biUnion.mpr
    ⟨StepLabel.outMark f, hl, by simp [StepOn.selections, StepLabel.outs]⟩
  rw [hC.2.2] at hfo
  exact Finset.notMem_empty f hfo

theorem base_state_good {C : Finset (StepLabel G G')} (hC : X.selections.IsBase C)
    {V : Config G' n} (hV : ∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff V f‖ < 4 * X.u')
    (q : Config G n) :
    let s : StepState n G G' := ⟨X.selections.support C, StepOn.patternOf C, V, q⟩
    X.IsPlaced s ∧ X.IsGoodAtMarks s ∧ ¬ hasOutput s.m ∧
    ∀ l ∈ C, X.supp l ⊆ s.B ∧ X.IsGood s (X.supp l) := by
  classical
  let s : StepState n G G' := ⟨X.selections.support C, StepOn.patternOf C, V, q⟩
  have hSupp (l) (hl : l ∈ C) : X.supp l ⊆ s.B := by
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨l, hl, hy⟩
  have hGood (l) (hl : l ∈ C) : X.IsGood s (X.supp l) := by
    intro f hf _
    exact hV f (Finset.mem_biUnion.mpr ⟨l, hl, hf⟩)
  have hget (k : Mark G G') (hk : k ∈ s.m) :
      ∃ l ∈ C, X.supp (StepOn.markLabel k) = X.supp l := by
    obtain ⟨l, hl, hkl⟩ := Finset.mem_biUnion.mp hk
    refine ⟨l, hl, ?_⟩
    cases l with
    | fineMark e b =>
      simp only [StepLabel.marks, Finset.mem_singleton] at hkl
      subst k
      simp [StepOn.markLabel, StepOn.supp, StepOn.place, StepLabel.IsMark]
    | blockMark Y =>
      simp only [StepLabel.marks, Finset.mem_singleton] at hkl
      subst k
      rfl
    | outMark f =>
      simp only [StepLabel.marks, Finset.mem_singleton] at hkl
      subst k
      rfl
    | old | prof | chart | term => simp [StepLabel.marks] at hkl
  refine ⟨?_, ?_, base_no_output X hC, fun l hl => ⟨hSupp l hl, hGood l hl⟩⟩
  · intro k hk
    obtain ⟨l, hl, hkl⟩ := hget k hk
    rw [hkl]
    exact hSupp l hl
  · intro k hk
    obtain ⟨l, hl, hkl⟩ := hget k hk
    rw [hkl]
    exact hGood l hl

open Classical in
theorem mark_card {C : Finset (StepLabel G G')} (hC : X.ValidSel C) :
    (StepOn.patternOf C).card = (C.filter StepLabel.IsMark).card := by
  classical
  let mark : StepLabel G G' → Mark G G' := fun l =>
    match l with
    | .fineMark e _ => Sum.inl e
    | .blockMark Y => Sum.inr (Sum.inl Y)
    | .outMark f => Sum.inr (Sum.inr f)
    | _ => Sum.inr (Sum.inl 0)
  have he : StepOn.patternOf C = (C.filter StepLabel.IsMark).image mark := by
    ext k
    constructor
    · intro hk
      obtain ⟨l, hl, hkl⟩ := Finset.mem_biUnion.mp hk
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, by
        cases l <;> simp_all [StepLabel.marks, StepLabel.IsMark]⟩, by
        cases l <;> simp_all [StepLabel.marks, mark]⟩
    · intro hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hl, hm⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_biUnion.mpr ⟨l, hl, by cases l <;> simp_all [StepLabel.marks,
        StepLabel.IsMark, mark]⟩
  rw [he]
  apply Finset.card_image_of_injOn
  intro l hl l' hl' hh
  obtain ⟨hl, hm⟩ := Finset.mem_filter.mp hl
  obtain ⟨hl', hm'⟩ := Finset.mem_filter.mp hl'
  cases l <;> cases l' <;> simp_all [StepLabel.IsMark, mark]
  rename_i e b e' b'
  subst e'
  cases b <;> cases b' <;> simp_all
  all_goals exact False.elim (hC.declared e (by aesop))

end SigmaModel.IntegralBase

