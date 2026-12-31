module

public import SigmaModel.Defs.Hist.Trial

/-!
# p.cpt.history/smooth: a trial ratio changes only the attempt factors (P2:L1815)

`HistoryTrialPartition` and `HistoryTrialTests` read a history under `d.trial f θ`. The words,
the maps, the validity of words and the reference law of collections are those of `d`; only the
pass and fail factors change. The compiled matches on a mark keep the rule family as a parameter,
so these facts are proved by cases and not by reflexivity.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryTrial

section Rules

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B] [Fintype J]
  [LinearOrder J] {n : ℕ} {block : X → B} {obsBlock : Y → B}
  (rules : J → MoveRule X Y B block obsBlock n) (P : ∀ j, (rules j).RatioFamily) (θ : ℝ)
  {budget : ℕ}

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem attemptMap_ratio (a : Attempt rules) :
    attemptMap (rules := fun j => (P j).ruleAt θ) a = attemptMap (rules := rules) a := by
  rcases a with ⟨j, _ | m⟩ <;> rfl

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem pending_ratio (g : Word rules (budget := budget)) (k : ℕ) :
    Word.pending (rules := fun j => (P j).ruleAt θ) (budget := budget) g k =
      Word.pending (rules := rules) g k := by
  unfold Word.pending
  congr 1
  funext A a
  rcases a with ⟨j, _ | m⟩ <;> rfl

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem valid_ratio (g : Word rules (budget := budget)) :
    Word.Valid (rules := fun j => (P j).ruleAt θ) (budget := budget) g =
      Word.Valid (rules := rules) g := by
  unfold Word.Valid
  simp only [pending_ratio]
  rfl

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem isHistory_ratio (cap : ℕ) (g : Word rules (budget := budget)) :
    Word.IsHistory (rules := fun j => (P j).ruleAt θ) (budget := budget) cap g =
      Word.IsHistory (rules := rules) cap g := by
  unfold Word.IsHistory
  rw [valid_ratio]
  rfl

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem collectionValid_ratio (cap : ℕ) (γ : Collection rules budget) :
    Collection.Valid (rules := fun j => (P j).ruleAt θ) (budget := budget) cap γ =
      Collection.Valid (rules := rules) cap γ := by
  have h : (Word.IsHistory (rules := fun j => (P j).ruleAt θ) (budget := budget) cap :
      Word rules (budget := budget) → Prop) = Word.IsHistory (rules := rules) cap :=
    funext fun g => isHistory_ratio rules P θ cap g
  unfold Collection.Valid
  rw [h]
  rfl

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem collectionReference_ratio (cap : ℕ) :
    (collectionReference (rules := fun j => (P j).ruleAt θ) (budget := budget) cap :
      Measure (Collection rules budget)) = collectionReference (rules := rules) cap := by
  have h₁ : (historyReference (rules := fun j => (P j).ruleAt θ) (budget := budget) cap :
      Measure (Word rules (budget := budget))) = historyReference (rules := rules) cap := by
    have hs : {g : Word rules (budget := budget) |
          Word.IsHistory (rules := fun j => (P j).ruleAt θ) (budget := budget) cap g} =
        {g : Word rules (budget := budget) | Word.IsHistory (rules := rules) cap g} := by
      ext g
      exact iff_of_eq (isHistory_ratio rules P θ cap g)
    exact congrArg (wordReference (rules := rules) (budget := budget)).restrict hs
  have h₂ : {γ : Collection rules budget |
        Collection.Valid (rules := fun j => (P j).ruleAt θ) (budget := budget) cap γ} =
      {γ : Collection rules budget | Collection.Valid (rules := rules) cap γ} := by
    ext γ
    exact iff_of_eq (collectionValid_ratio rules P θ cap γ)
  unfold collectionReference
  rw [h₁]
  exact congrArg _ h₂

end Rules

section Step

variable {X Y J : Type} {R n : ℕ} [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] [Fintype J] [LinearOrder J]
  (d : StepData X Y (Site R R) J n) (f : TrialFactors d) (θ : ℝ)

omit [NeZero R] [DecidableEq X] [DecidableEq Y] in
theorem reference_trial (E : Set d.Word) :
    ((d.trial f θ).weights E).reference =
      (collectionReference d.cap : Measure d.Collection) :=
  collectionReference_ratio d.rules f θ d.cap

end Step

end SigmaModel.HistoryTrial
