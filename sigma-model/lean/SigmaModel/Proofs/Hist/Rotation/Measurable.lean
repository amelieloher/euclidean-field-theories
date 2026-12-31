module

public import SigmaModel.Proofs.Hist.Rotation.Chart

/-!
# Measurability of the inverse history (P2:L1787–1800)

For the reverse kernel in `HistoryRotation`: at a fixed state the inverse history of a
collection is a measurable function of the collection.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryRotation

variable {X Y B J : Type} [DecidableEq B] {block : X → B} {obsBlock : Y → B} {n : ℕ}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}
  (hm : ∀ j, Measurable (fun r : (rules j).Mark × State X Y n =>
    ((rules j).map r.1).symm r.2))

include hm

/-- One inverse attempt, as a function of its recorded mark and the state. -/
private theorem measurable_step (j : J) :
    Measurable (fun x : (Unit ⊕ (rules j).Mark) × State X Y n =>
      (attemptMap (⟨j, x.1.getRight?⟩ : Attempt rules)).symm x.2) := by
  have h : Measurable (Sum.elim (fun p : Unit × State X Y n => p.2)
      (fun p : (rules j).Mark × State X Y n => ((rules j).map p.1).symm p.2)) :=
    measurable_snd.sumElim (hm j)
  have he : (fun x : (Unit ⊕ (rules j).Mark) × State X Y n =>
      (attemptMap (⟨j, x.1.getRight?⟩ : Attempt rules)).symm x.2) =
      Sum.elim (fun p : Unit × State X Y n => p.2)
        (fun p : (rules j).Mark × State X Y n => ((rules j).map p.1).symm p.2) ∘
        MeasurableEquiv.sumProdDistrib Unit (rules j).Mark (State X Y n) := by
    funext x
    obtain ⟨_ | mark, z⟩ := x <;> rfl
  rw [he]
  exact h.comp (MeasurableEquiv.measurable _)

private theorem measurable_marks (k : ℕ) (label : Fin k → J) :
    Measurable (fun x : (∀ i, Unit ⊕ (rules (label i)).Mark) × State X Y n =>
      back (List.ofFn fun i => (⟨label i, (x.1 i).getRight?⟩ : Attempt rules)) x.2) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, back_nil]
    exact measurable_snd
  | succ k ih =>
    simp only [List.ofFn_succ, back_cons]
    have ht : Measurable (fun x : (∀ i, Unit ⊕ (rules (label i)).Mark) × State X Y n =>
        ((fun i : Fin k => x.1 i.succ), x.2)) :=
      (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_fst).prodMk
        measurable_snd
    have h0 : Measurable (fun x : (∀ i, Unit ⊕ (rules (label i)).Mark) × State X Y n =>
        x.1 0) := (measurable_pi_apply 0).comp measurable_fst
    exact (measurable_step hm (label 0)).comp
      (h0.prodMk ((ih fun i => label i.succ).comp ht))

theorem measurable_wordUndo [Finite J] :
    Measurable (fun x : Word rules (budget := budget) × State X Y n => x.1.undo x.2) := by
  let mk : ∀ s : Shape J budget,
      (s.1 → ℝ) × Marks rules s → Word rules (budget := budget) := fun s p => ⟨s, p⟩
  have hmk : ∀ s, MeasurableEmbedding (mk s) := by
    intro s
    have hinj : Function.Injective (mk s) := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    have hset : ∀ t : Set (Word rules (budget := budget)),
        (∀ s', MeasurableSet (mk s' ⁻¹' t)) → MeasurableSet t := fun t ht => by
      simpa only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.map_def,
        Sigma.instMeasurableSpace] using ht
    refine ⟨hinj, fun t ht => ?_, fun t ht => hset _ fun s' => ?_⟩
    · simp only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.map_def] at ht
      exact ht s
    · by_cases h : s' = s
      · subst h
        rwa [Set.preimage_image_eq _ hinj]
      · have he : mk s' ⁻¹' (mk s '' t) = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun x hx => ?_
          obtain ⟨y, _, hy⟩ := hx
          exact h (congrArg Sigma.fst hy).symm
        rw [he]
        exact MeasurableSet.empty
  intro t ht
  set f := fun x : Word rules (budget := budget) × State X Y n => x.1.undo x.2 with hf
  have hcover : f ⁻¹' t = ⋃ s, Prod.map (mk s) id '' ((f ∘ Prod.map (mk s) id) ⁻¹' t) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      obtain ⟨⟨s, p⟩, z⟩ := x
      exact ⟨s, (p, z), hx, rfl⟩
    · rintro ⟨s, y, hy, rfl⟩
      exact hy
  rw [hcover]
  refine MeasurableSet.iUnion fun s => ?_
  refine ((hmk s).prodMap MeasurableEmbedding.id).measurableSet_image.mpr ?_
  have hs : Measurable (f ∘ Prod.map (mk s) id) := by
    have hg : Measurable (fun x : ((s.1 → ℝ) × Marks rules s) × State X Y n =>
        ((x.1.2, x.2) : (∀ i, Unit ⊕ (rules (s.2.2 i).1).Mark) × State X Y n)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have h := (measurable_marks hm s.2.1.val fun i => (s.2.2 i).1).comp hg
    have he : f ∘ Prod.map (mk s) id =
        fun x => back (List.ofFn fun i => (⟨(s.2.2 i).1, (x.1.2 i).getRight?⟩ : Attempt rules))
          x.2 := by
      funext x
      exact undo_eq_back _ _
    rw [he]
    exact h
  exact hs ht

theorem measurable_collectionUndo [Fintype J] [LinearOrder J] (z : State X Y n) :
    Measurable (fun γ : Collection rules budget => Collection.undo γ z) := by
  let step : (Unit ⊕ Word rules (budget := budget)) × State X Y n → State X Y n :=
    fun x => Sum.elim (fun _ => x.2) (fun g => g.undo x.2) x.1
  have hstep : Measurable step := by
    have h : Measurable (Sum.elim (fun p : Unit × State X Y n => p.2)
        (fun p : Word rules (budget := budget) × State X Y n => p.1.undo p.2)) :=
      measurable_snd.sumElim (measurable_wordUndo hm)
    have he : step = Sum.elim (fun p : Unit × State X Y n => p.2)
        (fun p : Word rules (budget := budget) × State X Y n => p.1.undo p.2) ∘
        MeasurableEquiv.sumProdDistrib Unit (Word rules (budget := budget)) (State X Y n) := by
      funext x
      obtain ⟨_ | g, z⟩ := x <;> rfl
    rw [he]
    exact h.comp (MeasurableEquiv.measurable _)
  have hfold : ∀ (l : List J) (f : Collection rules budget → State X Y n), Measurable f →
      Measurable (fun γ => l.foldl (fun w j => step (γ j, w)) (f γ)) := by
    intro l
    induction l with
    | nil => exact fun f hf => hf
    | cons j t ih =>
      intro f hf
      exact ih (fun γ => step (γ j, f γ)) (hstep.comp ((measurable_pi_apply j).prodMk hf))
  have he : (fun γ : Collection rules budget => Collection.undo γ z) =
      fun γ => (Finset.univ.sort (· ≤ ·) : List J).foldl (fun w j => step (γ j, w)) z := by
    funext γ
    have hsort : (members γ).sort (· ≤ ·) =
        (Finset.univ.sort (· ≤ ·) : List J).filter fun j => (γ j).isRight := by
      set l := (Finset.univ.sort (· ≤ ·) : List J).filter fun j => (γ j).isRight with hl
      have hnd : l.Nodup := (Finset.sort_nodup _ _).filter _
      have hset : l.toFinset = members γ := by
        ext j
        simp [hl, members]
      rw [← hset]
      exact (List.toFinset_sort (· ≤ ·) hnd).mpr ((Finset.pairwise_sort _ _).filter _)
    unfold Collection.undo memberList
    rw [hsort]
    generalize (Finset.univ.sort (· ≤ ·) : List J) = l
    induction l generalizing z with
    | nil => rfl
    | cons j t ih =>
      rw [List.foldl_cons]
      rcases hj : γ j with u | g
      · have h0 : (γ j).isRight = false := by rw [hj]; rfl
        have h1 : step (Sum.inl u, z) = z := (rfl)
        rw [List.filter_cons_of_neg (by simp [h0]), h1]
        exact ih z
      · have h0 : (γ j).isRight = true := by rw [hj]; rfl
        have h1 : step (Sum.inr g, z) = g.undo z := (rfl)
        have h2 : (γ j).getRight? = some g := by rw [hj]; rfl
        rw [List.filter_cons_of_pos (by simp [h0]), h1]
        simp only [List.filterMap_cons, h2, List.foldl_cons]
        exact ih _
  rw [he]
  exact hfold _ _ measurable_const

end SigmaModel.HistoryRotation
