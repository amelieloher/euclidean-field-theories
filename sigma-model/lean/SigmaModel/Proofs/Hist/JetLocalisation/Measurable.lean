module

public import SigmaModel.Statements.Hist.Log
public import SigmaModel.Proofs.Hist.JetInsertion.Measurable

/-! Measurability of the short test in `HistoryJetLocalisation`, P2:L2243–2247. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath M : ℝ} {P s : ℕ}
  {E L : Set d.Word} {r : State X Y n} {I : Fin m → X ⊕ Y} {w : Fin m → Amb n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurableSet_shortHistory : MeasurableSet (shortHistory d M s) :=
  measurableSet_word_shape (fun g => 8 * M * g.count ≤ s)

theorem measurable_shortCollection (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) (hE : MeasurableSet E) :
    Measurable (shortCollection d E r M s I) := by
  classical
  have hw : Measurable (fun g : d.Word => d.localWeight g r) :=
    measurable_localWeight hp hs r
  have hcond : MeasurableSet {g : d.Word | g ∉ E ∧ g ∈ shortHistory d M s ∧
      0 < d.localWeight g r ∧
      (g.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty} :=
    hE.compl.inter (measurableSet_shortHistory.inter
      ((measurableSet_lt measurable_const hw).inter (measurableSet_word_shape
        (fun g => ((g.1.biUnion fun j => (d.rules j).patch) ∩
          Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty))))
  refine Measurable.of_eval fun j => ?_
  let f : Unit ⊕ d.Word → Unit ⊕ d.Word :=
    Sum.elim Sum.inl (fun g => if g ∈ {g : d.Word | g ∉ E ∧ g ∈ shortHistory d M s ∧
        0 < d.localWeight g r ∧
        (g.sites ∩ Compact.neighbourhood (jetSites d I Finset.univ) s).Nonempty}
      then Sum.inr g else Sum.inl ())
  have hf : Measurable f :=
    measurable_inl.sumElim (Measurable.ite hcond measurable_inr measurable_const)
  have he : (fun γ : d.Collection => shortCollection d E r M s I γ j) = f ∘ (fun γ => γ j) := by
    funext γ
    cases h : γ j <;> simp only [shortCollection, f, Function.comp_apply, h,
      Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq]
  rw [he]
  exact hf.comp (measurable_pi_apply j)

omit [NeZero R] in
theorem insertionTerm_exclusion (η : d.Collection)
    {A : Finset (Fin m)} (Q : Finpartition (Finset.univ \ A)) :
    insertionTerm d E L r I w η Q = insertionTerm d (E ∪ Lᶜ) Set.univ r I w η Q := by
  classical
  unfold insertionTerm
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have h : insertionAllowed d g E L r I η ↔
      insertionAllowed d g (E ∪ Lᶜ) Set.univ r I η := by
    simp only [insertionAllowed, Set.mem_union, Set.mem_compl_iff, not_or, not_not,
      Set.mem_univ, true_and, and_assoc]
  simp only [h]

omit [NeZero R] in
theorem insertionTest_exclusion (η : d.Collection) (hL : ∀ g ∈ memberList η, g ∈ L) :
    insertionTest d E L r I w η = insertionTest d (E ∪ Lᶜ) Set.univ r I w η := by
  classical
  have h : d.active E r η ↔ d.active (E ∪ Lᶜ) r η := by
    constructor
    · intro h
      refine ⟨h.1, h.2.1, fun g hg => ⟨?_, (h.2.2 g hg).2⟩⟩
      simp [(h.2.2 g hg).1, hL g hg]
    · intro h
      exact ⟨h.1, h.2.1, fun g hg =>
        ⟨fun hg' => (h.2.2 g hg).1 (Or.inl hg'), (h.2.2 g hg).2⟩⟩
  simp only [insertionTest, h, insertionTerm_exclusion (E := E) (L := L)]

theorem measurable_shortInsertionTest (hp : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) (hE : MeasurableSet E)
    (hTest : Measurable (insertionTest d (E ∪ (shortHistory d M s)ᶜ) Set.univ r I w)) :
    Measurable (shortInsertionTest d E r M s I w) := by
  have hEq : shortInsertionTest d E r M s I w =
      insertionTest d (E ∪ (shortHistory d M s)ᶜ) Set.univ r I w ∘
        shortCollection d E r M s I := by
    funext γ
    apply insertionTest_exclusion
    intro g hg
    obtain ⟨j, hj⟩ := HistoryJetInsertion.mem_memberList.mp hg
    classical
    unfold shortCollection at hj
    cases h : γ j with
    | inl u => simp [h] at hj
    | inr k =>
      simp only [h] at hj
      split at hj
      · next hk =>
        cases Sum.inr.inj hj
        exact hk.2.1
      · cases hj
  rw [hEq]
  exact hTest.comp (measurable_shortCollection hp hs hE)

end SigmaModel.HistoryJetLocalisation


