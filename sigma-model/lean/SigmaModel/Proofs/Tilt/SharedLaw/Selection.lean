module

public import SigmaModel.Proofs.Tilt.SharedLaw.Encoding

/-!
# Measurable word selection for TiltSharedLaw (P2:L1781, L1823–1830, L5670)
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt SigmaModel.HistoryRunLaw

namespace SigmaModel.TiltSharedLaw

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J]
  {n R : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)
  {Ω : J → Type} (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)

omit [Fintype X] [Fintype Y] [NeZero R] in
private theorem full_shape_eq {g h : d.Word} (hg : g ∈ fullWords d) (hh : h ∈ fullWords d)
    (ha : g.attempts = h.attempts) : g.1 = h.1 := by
  have hA := hg.2.trans hh.2.symm
  have hm : g.1.2.1 = h.1.2.1 := Fin.ext (by
    simpa only [Hist.Word.attempts, List.length_ofFn] using congrArg List.length ha)
  obtain ⟨⟨A, ⟨m,s⟩⟩, u⟩ := g
  obtain ⟨⟨B, ⟨k,t⟩⟩, v⟩ := h
  change A = B at hA
  change m = k at hm
  subst B k
  have ef : (fun i => (⟨(s i).1, (u.2 i).getRight?⟩ : Attempt d.rules)) =
      fun i => ⟨(t i).1, (v.2 i).getRight?⟩ :=
    List.ofFn_inj.mp ha
  have he : s = t := by
    funext i
    have e := congrFun ef i
    refine Prod.ext (congrArg Sigma.fst e) ?_
    exact ((hg.1.2.1 i).2.1).symm.trans
      ((congrArg (fun a : Attempt d.rules => a.2.isSome) e).trans (hh.1.2.1 i).2.1)
  subst t
  rfl

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem full_candidate_unique {z : State X Y n × Seeds J Ω d.budget}
    {s t : Shape J d.budget} (hs : candidate d out s z ∈ fullWords d)
    (ht : candidate d out t z ∈ fullWords d) : s = t :=
  full_shape_eq d hs ht ((candidate_attempts d out s z hs).trans
    (candidate_attempts d out t z ht).symm)

private def emptyWord : d.Word :=
  ⟨(∅, ⟨0, fun i => i.elim0⟩), (fun _ => 0, fun i => i.elim0)⟩

/-- Select the full valid candidate when it exists. -/
def selectWord (z : State X Y n × Seeds J Ω d.budget) : d.Word := by
  classical
  exact if h : ∃ s, candidate d out s z ∈ fullWords d then candidate d out h.choose z
    else emptyWord d

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem selectWord_eq {z : State X Y n × Seeds J Ω d.budget} {s : Shape J d.budget}
    (h : candidate d out s z ∈ fullWords d) :
    selectWord d out z = candidate d out s z := by
  classical
  have he : ∃ t, candidate d out t z ∈ fullWords d := ⟨s,h⟩
  unfold selectWord
  rw [dite_eq_left he, full_candidate_unique d out he.choose_spec h]

omit [Fintype X] [Fintype Y] [NeZero R] in
theorem measurable_selectWord [∀ j, MeasurableSpace (Ω j)]
    (hn : ∀ j, (d.rules j).Normalized) (ho : ∀ j, Measurable (out j)) :
    Measurable (selectWord d out) := by
  classical
  intro E hE
  let A (s : Shape J d.budget) := candidate d out s ⁻¹' fullWords d
  have hA : ∀ s, MeasurableSet (A s) := fun s =>
    measurable_candidate d out hn ho s measurableSet_fullWords
  have hB : MeasurableSet {z | emptyWord d ∈ E ∧ z ∉ ⋃ s, A s} :=
    MeasurableSet.inter (by exact measurable_const hE) (MeasurableSet.iUnion hA).compl
  have he : selectWord d out ⁻¹' E =
      (⋃ s, A s ∩ candidate d out s ⁻¹' E) ∪ {z | emptyWord d ∈ E ∧ z ∉ ⋃ s, A s} := by
    ext z
    by_cases hz : ∃ s, candidate d out s z ∈ fullWords d
    · obtain ⟨s,hs⟩ := hz
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, not_exists, selectWord_eq d out hs]
      refine ⟨fun h => Or.inl ⟨s,hs,h⟩, ?_⟩
      · rintro (⟨t,ht,h⟩ | ⟨_,h⟩)
        · rwa [full_candidate_unique d out hs ht]
        · exact (h s hs).elim
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, selectWord, dite_eq_right hz]
      exact ⟨fun h => Or.inr ⟨h, hz⟩, fun h => h.elim
        (fun ⟨s, hs, _⟩ => (hz ⟨s, hs⟩).elim) And.left⟩
  rw [he]
  exact (MeasurableSet.iUnion fun s =>
    (hA s).inter (measurable_candidate d out hn ho s hE)).union hB

end

end SigmaModel.TiltSharedLaw

