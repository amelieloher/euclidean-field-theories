module

public import SigmaModel.Proofs.Hist.JetLocalisation.Guard
public import SigmaModel.Proofs.Hist.BirthScore.Words
public import SigmaModel.Proofs.Hist.BirthRates.Words
public import SigmaModel.Proofs.Hist.LocalAgreement.Retained
public import SigmaModel.Proofs.Hist.Log.Tools

/-! Mixed energy increments for `HistoryJetLocalisation`, P2:L2264–2268 and P2:L2280. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α : ℝ} {P sStar : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
/-- Inserting a compatible list preserves validity and changes spins only on its moving sets. -/
theorem insertList_fixed (hp : RuleProperties d C P c₀ cPath)
    (l : List d.Word) (hl : ∀ g ∈ l, g.IsHistory d.cap)
    (hpair : l.Pairwise Word.compatible)
    (η : d.Collection) (hη : Collection.Valid d.cap η)
    (hc : ∀ g ∈ l, ∀ h ∈ memberList η, g.compatible h)
    (A : Finset (Site R R)) (hA : ∀ g ∈ l, g.moving ⊆ A) (r : State X Y n) :
    Collection.Valid d.cap (l.foldl Collection.insert η) ∧
    (∀ a ∈ memberList (l.foldl Collection.insert η), a ∈ memberList η ∨ a ∈ l) ∧
    d.Agree (Finset.univ \ A) (Collection.undo η r)
      (Collection.undo (l.foldl Collection.insert η) r) := by
  induction l generalizing η with
  | nil => exact ⟨hη, fun _ ha => Or.inl ha, fun _ _ => rfl⟩
  | cons g l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
    have hg := hl g List.mem_cons_self
    have hgc := hc g List.mem_cons_self
    have hv := HistoryBirthScore.insert_valid hη hg hgc
    have hperm := HistoryBirthScore.insert_perm hη hg hgc
    have hc' : ∀ a ∈ l, ∀ h ∈ memberList (Collection.insert η g), a.compatible h := by
      intro a ha h hh
      rcases List.mem_cons.mp (hperm.mem_iff.mp hh) with rfl | hh
      · exact (hhead a ha).symm
      · exact hc a (List.mem_cons_of_mem _ ha) h hh
    obtain ⟨hV', hmem, hfix⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) htail
      (Collection.insert η g) hv hc' (fun a ha => hA a (List.mem_cons_of_mem _ ha))
    have hmem' (a : d.Word) (ha : a ∈ memberList ((g :: l).foldl Collection.insert η)) :
        a ∈ memberList η ∨ a ∈ g :: l := by
      rcases hmem a ha with ha | ha
      · rcases List.mem_cons.mp (hperm.mem_iff.mp ha) with rfl | ha
        · exact Or.inr List.mem_cons_self
        · exact Or.inl ha
      · exact Or.inr (List.mem_cons_of_mem _ ha)
    refine ⟨hV', hmem', fun z hz => ?_⟩
    have hz' : d.blockOf z ∉ g.moving := fun h => (Finset.mem_sdiff.mp hz).2
      (hA g List.mem_cons_self h)
    have hfirst := HistoryBirthRates.undo_outside hp.locality hg (Collection.undo η r) z hz'
    rw [← HistoryBirthScore.undo_insert hp hη hg hgc] at hfirst
    exact hfirst.symm.trans (hfix z hz)

omit [DecidableEq X] [DecidableEq Y] in
theorem insertMany_fixed (hp : RuleProperties d C P c₀ cPath)
    {S : Finset (Finset (Fin m))} (g : S → d.Word) (η : d.Collection)
    (hη : Collection.Valid d.cap η) {E L : Set d.Word} {r : State X Y n}
    {I : Fin m → X ⊕ Y} (hg : insertionAllowed d g E L r I η)
    (A : Finset (Site R R)) (hA : ∀ j, (g j).moving ⊆ A) :
    Collection.Valid d.cap (insertMany d g η) ∧
    (∀ a ∈ memberList (insertMany d g η), a ∈ memberList η ∨ ∃ j, g j = a) ∧
    d.Agree (Finset.univ \ A) (Collection.undo η r) (Collection.undo (insertMany d g η) r) := by
  let l : List d.Word := S.attach.toList.map g
  have hfold : l.foldl Collection.insert η = insertMany d g η := by
    rw [List.foldl_map]
    rfl
  rw [← hfold]
  have hl : ∀ a ∈ l, a.IsHistory d.cap := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact (hg.1 j).1
  have hpair : l.Pairwise Word.compatible := by
    rw [List.pairwise_map]
    exact (Finset.nodup_toList _).pairwise_of_forall_ne fun j _ k _ hne => hg.2 j k hne
  have hc : ∀ a ∈ l, ∀ h ∈ memberList η, a.compatible h := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact (hg.1 j).2.2.2.2.2
  have hA' : ∀ a ∈ l, a.moving ⊆ A := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact hA j
  obtain ⟨hv, hm, hf⟩ := insertList_fixed hp l hl hpair η hη hc A hA' r
  refine ⟨hv, fun a ha => (hm a ha).imp_right ?_, hf⟩
  intro ha
  obtain ⟨j, _, hj⟩ := List.mem_map.mp ha
  exact ⟨j, hj⟩

/-- The insertion increment is stable when both undone configurations agree near the moving set. -/
theorem exponent_increment_sub_le (hb : 0 ≤ d.b) (hi : Incoming d C P α sStar)
    (A : Finset (Site R R)) (s : ℕ) (hs : sStar ≤ s) {r r' : State X Y n}
    (η ξ η' ξ' : d.Collection)
    (hη : Collection.undo η r ∈ d.chart) (hξ : Collection.undo ξ r ∈ d.chart)
    (hη' : Collection.undo η' r' ∈ d.chart) (hξ' : Collection.undo ξ' r' ∈ d.chart)
    (hfix : d.Agree (Finset.univ \ A) (Collection.undo η r) (Collection.undo ξ r))
    (hfix' : d.Agree (Finset.univ \ A) (Collection.undo η' r') (Collection.undo ξ' r'))
    (ha : d.Agree (Compact.neighbourhood A s) (Collection.undo η r) (Collection.undo η' r'))
    (ha' : d.Agree (Compact.neighbourhood A s) (Collection.undo ξ r) (Collection.undo ξ' r')) :
    |(d.exponent r ξ - d.exponent r η) - (d.exponent r' ξ' - d.exponent r' η')| ≤
      C * d.b ^ (P + 1) * A.card * Real.exp (-α * s) := by
  have h := hi.increment A s hs _ hη _ hξ _ hη' _ hξ' hfix hfix' ha ha'
  have he : (d.exponent r ξ - d.exponent r η) - (d.exponent r' ξ' - d.exponent r' η') =
      -d.b * ((d.energy (Collection.undo ξ r) - d.energy (Collection.undo η r)) -
        (d.energy (Collection.undo ξ' r') - d.energy (Collection.undo η' r'))) := by
    unfold StepData.exponent
    ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg hb]
  calc
    _ ≤ d.b * (C * d.b ^ P * A.card * Real.exp (-α * s)) :=
      mul_le_mul_of_nonneg_left h hb
    _ = _ := by rw [pow_succ]; ring

end SigmaModel.HistoryJetLocalisation
