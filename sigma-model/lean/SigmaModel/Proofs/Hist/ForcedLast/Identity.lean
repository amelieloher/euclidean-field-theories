module

public import SigmaModel.Proofs.Hist.ForcedLast.Reference

/-!
# Full valid runs and collections, for `HistoryForcedLast.Stmt`
(P2:L1839–1864).

`lintegral_word_collection`: a nonnegative function of the collection which
vanishes outside valid reconstructible collections has the same integral against
the reference measure of full valid runs and against the collection reference.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryForcedLast

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

set_option linter.unusedSectionVars false

/-- The slot shapes of a full word of shape `s`. -/
noncomputable def componentsOf (rules : J → MoveRule X Y B block obsBlock n)
    (s : Shape J budget) : J → Shape J budget :=
  fun j => shapeRestrict s (slotSet rules s j)

/-- The slot data of a full word. -/
noncomputable def familyOf (s : Shape J budget) (x : Data rules s) :
    Family rules (componentsOf rules s) := fun j => localData s j x

theorem collection_eq_slots (s : Shape J budget) (x : Data rules s) :
    Hist.Word.collection (rules := rules) (budget := budget) ⟨s, x⟩ =
      slots (componentsOf rules s) (familyOf s x) :=
  collection_eq _

theorem assemble_familyOf (s : Shape J budget) (hs : s.1 = Finset.univ) (x : Data rules s) :
    assemble (componentsOf rules s) (familyOf s x)
      (fun k => x.1 ⟨k.val, hs ▸ Finset.mem_univ _⟩) = priorityOf s x.1 := by
  funext k
  have hk : k ∈ s.1 := hs ▸ Finset.mem_univ _
  unfold assemble
  split
  · rfl
  · unfold priorityOf
    rw [dite_eq_left hk]

theorem slotSet_congr {s t : Shape J budget} (h : s.failures = t.failures) :
    slotSet rules s = slotSet rules t := by
  funext j
  have hc : ∀ k, shapeComponent rules s k = shapeComponent rules t k := by
    intro k
    ext l
    rw [mem_shapeComponent, mem_shapeComponent, h]
  unfold slotSet
  simp only [h, hc]

theorem run_congr {N : J → Finset J} {p p' : J → ℝ} {S P : Finset J} {w : List (J × Bool)}
    (h : ∀ k ∈ S, p k = p' k) (hP : P ⊆ S) (hr : Run N p S P w) : Run N p' S P w := by
  induction w generalizing P with
  | nil => exact hr
  | cons a w ih =>
    refine ⟨hr.1, fun k hk => ?_, ih ?_ hr.2.2⟩
    · have := hr.2.1 k hk
      unfold Before at this ⊢
      rwa [← h _ (hP hr.1), ← h _ (hP hk)]
    · unfold nextSet
      split
      · exact Finset.union_subset hP Finset.inter_subset_right
      · exact (Finset.erase_subset _ _).trans hP

/-- A flagged letter of a word lies in the slot of its component. -/
theorem flagged_slot {s : Shape J budget} {a : J × Bool} (ha : a ∈ shapeWord s)
    (h : a.2 = true) : ∃ j, a.1 ∈ slotSet rules s j := by
  have hf : a.1 ∈ s.failures := (mem_failures s a.1).2 (by
    have e : (a.1, true) = a := Prod.ext rfl h.symm
    rwa [e])
  obtain ⟨j, hj⟩ := exists_slot (rules := rules) hf
  exact ⟨j, hj (self_mem_neighbours a.1)⟩

theorem goodSlot_flagged {cap : ℕ} {j : J} {s : Shape J budget} (h : GoodSlot rules cap j s) :
    ∀ a ∈ shapeWord s, a.2 = true → neighbours rules a.1 ⊆ s.1 := by
  intro a ha ht
  rcases h with rfl | h
  · rw [shapeWord_emptyShape] at ha
    exact absurd ha List.not_mem_nil
  · have hf : a.1 ∈ s.failures := (mem_failures s a.1).2 (by
      have e : (a.1, true) = a := Prod.ext rfl ht.symm
      rwa [e])
    rw [h.2.1]
    exact fun l hl => (mem_neighbourhood _ _).2 ⟨a.1, hf, hl⟩

/-- The full word is determined by its priorities and its slots. -/
theorem full_unique {s t : Shape J budget} {p : J → ℝ} (hs : s.1 = Finset.univ)
    (ht : t.1 = Finset.univ) (hc : componentsOf rules s = componentsOf rules t)
    (hrs : Run (neighbours rules) p Finset.univ Finset.univ (shapeWord s))
    (hrt : Run (neighbours rules) p Finset.univ Finset.univ (shapeWord t)) : s = t := by
  have hfree : ∀ u : Shape J budget, componentsOf rules u = componentsOf rules s →
      ∀ a ∈ shapeWord u, (∀ j, a.1 ∉ (componentsOf rules s j).1) → a.2 = false := by
    intro u hu a ha h
    cases h2 : a.2
    · rfl
    obtain ⟨j, hj⟩ := flagged_slot (rules := rules) ha h2
    exact absurd (show a.1 ∈ (componentsOf rules u j).1 from hj) (hu ▸ h j)
  refine shape_ext (hs.trans ht.symm) (run_unique (fun j => (componentsOf rules s j).1)
    hrs hrt (fun j => ?_) (hfree s rfl) (hfree t hc.symm))
  have h1 : shapeWord (componentsOf rules s j) = (shapeWord s).filter
      fun a => decide (a.1 ∈ (componentsOf rules s j).1) := shapeWord_restrict _ _
  have h2 : shapeWord (componentsOf rules t j) = (shapeWord t).filter
      fun a => decide (a.1 ∈ (componentsOf rules t j).1) := shapeWord_restrict _ _
  rw [← h1, hc, h2]

/-- For priorities of the slots and of the free labels there is a full word, as soon as
some full valid word has these slots. -/
theorem full_exists {cap : ℕ} {c : J → Shape J budget} (hg : Good rules cap c)
    (y : Family rules c) (q : Free c → ℝ) (hy : LocalRuns c y)
    (hex : ∃ g : Hist.Word rules (budget := budget),
      g.Valid ∧ g.1.1 = Finset.univ ∧ g.collection = slots c y) :
    ∃ s : Shape J budget, s.1 = Finset.univ ∧ componentsOf rules s = c ∧
      Run (neighbours rules) (assemble c y q) Finset.univ Finset.univ (shapeWord s) := by
  obtain ⟨g, hv, hu, hcoll⟩ := hex
  have hcomp : componentsOf rules g.1 = c := by
    funext j
    have h := congrFun ((collection_eq g).symm.trans hcoll) j
    exact slot_shape h
  set w0 := shapeWord g.1 with hw0
  have hr0 : Run (neighbours rules) g.priority Finset.univ Finset.univ w0 :=
    hu ▸ ((valid_iff g).1 hv).2.2
  let p := assemble c y q
  let S : J ⊕ Free c → Finset J := Sum.elim (fun j => (c j).1) fun k => {k.val}
  let w : J ⊕ Free c → List (J × Bool) :=
    Sum.elim (fun j => shapeWord (c j)) fun k => [(k.val, false)]
  have hdisj : ∀ i j : J, i ≠ j → ∀ k, k ∈ (c i).1 → k ∉ (c j).1 := fun i j hij k hi =>
    Finset.disjoint_left.1 (hg.2 hij) hi
  have hpd : Pairwise (Function.onFun Disjoint S) := by
    rintro (i | i) (j | j) hij
    · exact hg.2 fun h => hij (h ▸ rfl)
    · exact Finset.disjoint_singleton_right.2 (j.2 i)
    · exact Finset.disjoint_singleton_left.2 (i.2 j)
    · refine Finset.disjoint_singleton.2 fun h => hij ?_
      rw [Subtype.ext h]
  have hrun : ∀ i, Run (neighbours rules) p (S i) (S i) (w i) := by
    rintro (j | k)
    · refine run_congr (p := priorityOf (c j) (y j).1) (fun k hk => ?_) le_rfl (hy j)
      have h : ∃ j, k ∈ (c j).1 := ⟨j, hk⟩
      have e : h.choose = j := by
        by_contra hne
        exact hdisj _ _ hne k h.choose_spec hk
      have hk' : k ∈ (c j).1 := hk
      have key : ∀ i (hi : k ∈ (c i).1), i = j → (y i).1 ⟨k, hi⟩ = (y j).1 ⟨k, hk'⟩ := by
        rintro i hi rfl
        rfl
      change priorityOf (c j) (y j).1 k = assemble c y q k
      unfold assemble priorityOf
      rw [dite_eq_left h, dite_eq_left hk']
      exact (key _ h.choose_spec e).symm
    · change Run (neighbours rules) p {k.val} {k.val} [(k.val, false)]
      refine ⟨Finset.mem_singleton_self _, fun l hl => ?_, ?_⟩
      · rw [Finset.mem_singleton.1 hl]
        exact before_refl _ _
      · simp [Run, nextSet]
  have hN : ∀ i, ∀ a ∈ w i, a.2 = true → neighbours rules a.1 ⊆ S i := by
    rintro (j | k) a ha ht
    · exact goodSlot_flagged (hg.1 j) a ha ht
    · obtain rfl := List.mem_singleton.1 ha
      exact absurd ht (by simp)
  obtain ⟨u, hur, _, _, huf⟩ := exists_run_family S w hpd hrun hN Finset.univ
  have hcover : ∀ k : J, ∃ i, k ∈ S i := by
    intro k
    by_cases h : ∃ j, k ∈ (c j).1
    · obtain ⟨j, hj⟩ := h
      exact ⟨.inl j, hj⟩
    · exact ⟨.inr ⟨k, not_exists.1 h⟩, Finset.mem_singleton_self k⟩
  have hU : Finset.univ.biUnion S = Finset.univ := by
    refine Finset.eq_univ_of_forall fun k => ?_
    obtain ⟨i, hi⟩ := hcover k
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
  rw [hU] at hur
  have h0f : ∀ i, w0.filter (fun a => decide (a.1 ∈ S i)) = w i := by
    rintro (j | k)
    · change w0.filter (fun a => decide (a.1 ∈ (c j).1)) = shapeWord (c j)
      rw [← hcomp]
      exact (shapeWord_restrict _ _).symm
    · change w0.filter (fun a => decide (a.1 ∈ ({k.val} : Finset J))) = [(k.val, false)]
      have hslot : ∀ j, slotSet rules g.1 j = (c j).1 := fun j =>
        congrArg Prod.fst (congrFun hcomp j)
      have hfl : ∀ a ∈ w0, a.2 = true → a.1 ≠ k.val := by
        intro a ha ht h
        obtain ⟨j, hj⟩ := flagged_slot (rules := rules) ha ht
        rw [hslot, h] at hj
        exact k.2 j hj
      have hcount : w0.countP (fun a => decide (a.1 = k.val)) = 1 := by
        rw [run_count_eq (self_mem_neighbours (rules := rules)) k.val hr0,
          ite_eq_left (Finset.mem_univ _)]
        intro a ha ht h
        obtain ⟨j, hj⟩ := flagged_slot (rules := rules) ha ht
        have hf : a.1 ∈ g.1.failures := (mem_failures g.1 a.1).2 (by
          have e : (a.1, true) = a := Prod.ext rfl ht.symm
          rwa [e])
        have hm := failed_slot hf hj h
        rw [hslot] at hm
        exact k.2 j hm
      have e : (fun a : J × Bool => decide (a.1 ∈ ({k.val} : Finset J))) =
          fun a => decide (a.1 = k.val) := by
        funext a
        simp only [Finset.mem_singleton]
      rw [e]
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.1
        (List.countP_eq_length_filter.symm.trans hcount)
      have hbm : b ∈ w0.filter fun a => decide (a.1 = k.val) := hb ▸ List.mem_singleton_self b
      obtain ⟨hb0, hbk⟩ := List.mem_filter.1 hbm
      have hbk : b.1 = k.val := of_decide_eq_true hbk
      rw [hb]
      refine congrArg (fun a => [a]) (Prod.ext hbk ?_)
      cases h2 : b.2
      · rfl
      · exact absurd hbk (hfl b hb0 h2)
  have hperm : u.Perm w0 := by
    rw [List.perm_iff_count]
    intro a
    obtain ⟨i, hi⟩ := hcover a.1
    have hd : decide (a.1 ∈ S i) = true := decide_eq_true hi
    rw [← List.count_filter (p := fun a => decide (a.1 ∈ S i)) (l := u) hd,
      ← List.count_filter (p := fun a => decide (a.1 ∈ S i)) (l := w0) hd,
      huf i (Finset.mem_univ _), h0f i]
  have hlen : u.length ≤ budget := by
    rw [hperm.length_eq, hw0, shapeWord_length]
    exact Nat.le_of_lt_succ g.1.2.1.isLt
  refine ⟨mkShape Finset.univ u hlen, rfl, ?_, ?_⟩
  · have hf : (mkShape Finset.univ u hlen).failures = g.1.failures := by
      ext k
      rw [mem_failures, mem_failures, shapeWord_mkShape, hperm.mem_iff]
    funext j
    have hs : slotSet rules (mkShape Finset.univ u hlen) j = (c j).1 := by
      rw [slotSet_congr hf, ← hcomp]
      rfl
    refine shape_ext hs ?_
    change shapeWord (shapeRestrict _ _) = _
    rw [shapeWord_restrict, shapeWord_mkShape, hs]
    exact huf (.inl j) (Finset.mem_univ _)
  · rw [shapeWord_mkShape]
    exact hur

/-- Exactly one full word has the given priorities and slots. -/
theorem sum_full_eq_one {cap : ℕ} {c : J → Shape J budget} (hg : Good rules cap c)
    (y : Family rules c) (q : Free c → ℝ) (hy : LocalRuns c y)
    (hex : ∃ g : Hist.Word rules (budget := budget),
      g.Valid ∧ g.1.1 = Finset.univ ∧ g.collection = slots c y)
    [DecidablePred fun s : Shape J budget => s.1 = Finset.univ ∧ componentsOf rules s = c] :
    (∑ s ∈ Finset.univ.filter fun s : Shape J budget =>
        s.1 = Finset.univ ∧ componentsOf rules s = c,
      {p : J → ℝ | Run (neighbours rules) p Finset.univ Finset.univ (shapeWord s)}.indicator
        (fun _ => (1 : ℝ≥0∞)) (assemble c y q)) = 1 := by
  obtain ⟨s, hs, hc, hr⟩ := full_exists hg y q hy hex
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hc⟩)]
  · exact Set.indicator_of_mem (by exact hr) _
  intro t ht hts
  obtain ⟨_, ht1, htc⟩ := Finset.mem_filter.1 ht
  refine Set.indicator_of_notMem (fun h => hts ?_) _
  exact full_unique ht1 hs (htc.trans hc.symm) h hr

section Integral

variable (rules) in
/-- The integrand on the slots, with the indicator of one full shape. -/
noncomputable def fullTerm (cap : ℕ) (Ψ : Hist.Collection rules budget → ℝ≥0∞)
    (s : Shape J budget) (c : J → Shape J budget) (q : Free c → ℝ) (y : Family rules c) :
    ℝ≥0∞ := by
  classical
  exact ({y : Family rules c | Good rules cap c ∧ LocalRuns c y}).indicator
      (fun y => Ψ (slots c y)) y *
    {p : J → ℝ | Run (neighbours rules) p Finset.univ Finset.univ (shapeWord s)}.indicator
      (fun _ => (1 : ℝ≥0∞)) (assemble c y q)

variable {Ψ : Hist.Collection rules budget → ℝ≥0∞} (hΨ : Measurable Ψ) (cap : ℕ)

include hΨ

theorem measurableSet_good (c : J → Shape J budget) :
    MeasurableSet {y : Family rules c | Good rules cap c ∧ LocalRuns c y} :=
  (MeasurableSet.const (Good rules cap c)).inter (measurableSet_localRuns c)

theorem measurable_fullTerm (s : Shape J budget) (c : J → Shape J budget) :
    Measurable fun z : Family rules c × (Free c → ℝ) => fullTerm rules cap Ψ s c z.2 z.1 := by
  unfold fullTerm
  refine Measurable.mul ?_ ?_
  · exact ((hΨ.comp (measurable_slots c)).indicator (measurableSet_good hΨ cap c)).comp
      measurable_fst
  · exact (measurable_const (a := (1 : ℝ≥0∞))).indicator
      (measurableSet_run (fun k => measurable_assemble c k) _ _ _)

variable (hp : ∀ j, IsProbabilityMeasure (rules j).reference)
  (hvalid : ∀ γ, Ψ γ ≠ 0 → Collection.Valid cap γ)

include hp hvalid

/-- The integral over one full shape, on its slots. -/
theorem lintegral_full_shape (s : Shape J budget) (hs : s.1 = Finset.univ) :
    (∫⁻ x, {x : Data rules s | Run (neighbours rules) (priorityOf s x.1) Finset.univ
        Finset.univ (shapeWord s)}.indicator
          (fun x => Ψ (Hist.Word.collection (rules := rules) (budget := budget) ⟨s, x⟩)) x
        ∂shapeMeasure rules s) =
      ∫⁻ q, ∫⁻ y, fullTerm rules cap Ψ s (componentsOf rules s) q y
        ∂(Measure.pi fun j => shapeMeasure rules (componentsOf rules s j))
        ∂(Measure.pi fun _ : Free (componentsOf rules s) => priorityReference) := by
  classical
  let c := componentsOf rules s
  have hmem : ∀ k : J, k ∈ s.1 := fun k => hs ▸ Finset.mem_univ k
  have := fun k => markReference_prob hp s k
  let f : ((j : J) × (c j).1) ⊕ Free c → s.1 :=
    Sum.elim (fun a => ⟨a.2.val, hmem _⟩) fun k => ⟨k.val, hmem _⟩
  have hd : ∀ i j : J, ∀ k, k ∈ (c i).1 → k ∈ (c j).1 → i = j := by
    intro i j k hi hj
    by_contra hij
    exact Finset.disjoint_left.1 (slotSet_disjoint (rules := rules) s hij) hi hj
  have hf : Function.Injective f := by
    intro u v huv
    have h : (f u).val = (f v).val := congrArg (fun z : s.1 => z.val) huv
    rcases u with ⟨i, a⟩ | a <;> rcases v with ⟨j, b⟩ | b
    · have h : a.val = b.val := h
      obtain rfl := hd i j a.val a.2 (h ▸ b.2)
      rw [Subtype.ext h]
    · have h : a.val = b.val := h
      exact absurd (h ▸ a.2) (b.2 i)
    · have h : a.val = b.val := h
      exact absurd (h.symm ▸ b.2) (a.2 j)
    · have h : a.val = b.val := h
      rw [Subtype.ext h]
  let g : ((j : J) × Fin (c j).2.1.val) → Fin s.2.1.val :=
    fun a => (positions s (slotSet rules s a.1)).get a.2
  have hg : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hm : ∀ (i : J) (a : Fin (positions s (slotSet rules s i)).length),
        (s.2.2 ((positions s (slotSet rules s i)).get a)).1 ∈ (c i).1 := fun i a =>
      of_decide_eq_true (List.mem_filter.1 (List.get_mem (positions s (slotSet rules s i)) a)).2
    have h' : (positions s (slotSet rules s i)).get a =
        (positions s (slotSet rules s j)).get b := h
    obtain rfl := hd i j _ (hm i a) (h' ▸ hm j b)
    have hn : (positions s (slotSet rules s i)).Nodup := (List.nodup_finRange _).filter _
    have := (List.nodup_iff_injective_get.1 hn) h'
    subst this
    rfl
  let H : Family rules c → (Free c → ℝ) → ℝ≥0∞ := fun y q => fullTerm rules cap Ψ s c q y
  have hH : Measurable (Function.uncurry H) := measurable_fullTerm hΨ cap s c
  have key := lintegral_pi_blocks (J := J) (I := s.1) (K := Fin s.2.1.val) (F := Free c)
    (α := fun j => (c j).1) (β := fun j => Fin (c j).2.1.val) (X := fun _ => ℝ)
    (Y := fun i => Unit ⊕ (rules (s.2.2 i).1).Mark) (fun _ => priorityReference)
    (markReference (rules := rules) s) f hf g hg H hH
  refine Eq.trans ?_ key
  have hm : Measurable fun x : Data rules s => {x : Data rules s |
      Run (neighbours rules) (priorityOf s x.1) Finset.univ Finset.univ
        (shapeWord s)}.indicator
      (fun x => Ψ (Hist.Word.collection (rules := rules) (budget := budget) ⟨s, x⟩)) x :=
    (hΨ.comp (measurable_collection.comp (measurable_sigma_mk s))).indicator
      (measurableSet_run (fun k => measurable_priorityOf s k) _ _ _)
  unfold shapeMeasure
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun p => lintegral_congr fun m => ?_
  have ha : assemble c (familyOf s (p, m)) (fun k => p ⟨k.val, hmem _⟩) = priorityOf s p :=
    assemble_familyOf s hs (p, m)
  have hcoll : Hist.Word.collection (rules := rules) (budget := budget) ⟨s, (p, m)⟩ =
      slots c (familyOf s (p, m)) := collection_eq_slots s (p, m)
  have hfam : (fun j => (fun a => p (f (.inl ⟨j, a⟩)), fun b => m (g ⟨j, b⟩))) =
      familyOf (rules := rules) s (p, m) := by
    funext j
    refine Prod.ext (funext fun a => ?_) rfl
    change p ⟨a.val, hmem _⟩ = priorityOf s p a.val
    unfold priorityOf
    rw [dite_eq_left (hmem _)]
  refine Eq.trans ?_ (congrArg (fun y => H y fun x => p (f (.inr x))) hfam).symm
  change _ = fullTerm rules cap Ψ s c (fun k => p ⟨k.val, hmem _⟩) (familyOf s (p, m))
  unfold fullTerm
  let R : Set (Data rules s) := {x | Run (neighbours rules) (priorityOf s x.1) Finset.univ
    Finset.univ (shapeWord s)}
  have hR : {p : J → ℝ | Run (neighbours rules) p Finset.univ Finset.univ
      (shapeWord s)}.indicator (fun _ => (1 : ℝ≥0∞))
        (assemble c (familyOf s (p, m)) fun k => p ⟨k.val, hmem _⟩) =
      R.indicator (fun _ => (1 : ℝ≥0∞)) (p, m) := by
    rw [ha]
    rfl
  rw [hR]
  change R.indicator (fun x => Ψ (Hist.Word.collection (rules := rules) (budget := budget)
    ⟨s, x⟩)) (p, m) = _
  by_cases hr : (p, m) ∈ R
  swap
  · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, mul_zero]
  rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, mul_one, hcoll]
  by_cases h0 : Ψ (slots c (familyOf s (p, m))) = 0
  · rw [h0]
    exact (Set.indicator_apply_eq_zero (f := fun y => Ψ (slots c y))
      (a := familyOf (rules := rules) s (p, m))).2 (fun _ => h0) |>.symm
  have hv := hvalid _ h0
  have hgood : ∀ j, GoodSlot rules cap j (c j) ∧ Run (neighbours rules)
      (priorityOf (c j) (familyOf (rules := rules) s (p, m) j).1) (c j).1 (c j).1
      (shapeWord (c j)) := by
    intro j
    by_cases he : c j = emptyShape
    · refine ⟨Or.inl he, ?_⟩
      have h1 : (c j).1 = ∅ := congrArg Prod.fst he
      have h2 : shapeWord (c j) = [] := by
        rw [he]
        exact shapeWord_emptyShape
      rw [h2]
      exact h1
    have hslot : slots c (familyOf s (p, m)) j =
        Sum.inr ⟨c j, familyOf s (p, m) j⟩ := ite_eq_right he
    obtain ⟨⟨hval, hcon, hN, hcount⟩, hj, hmin⟩ := hv.1 j _ hslot
    exact ⟨Or.inr ⟨hcon, hN, hcount, hj, hmin⟩, ((valid_iff _).1 hval).2.2⟩
  have hdis : Pairwise (Function.onFun Disjoint fun j => (c j).1) :=
    slotSet_disjoint (rules := rules) s
  exact (Set.indicator_of_mem (show familyOf s (p, m) ∈
    {y : Family rules c | Good rules cap c ∧ LocalRuns c y} from
    ⟨⟨fun j => (hgood j).1, hdis⟩, fun j => (hgood j).2⟩)
      (fun y => Ψ (slots c y))).symm

/-- The sum over the full shapes with given slots. -/
theorem sum_full_fiber
    (hex : ∀ γ, Ψ γ ≠ 0 → ∃ g : Hist.Word rules (budget := budget),
      g.Valid ∧ g.1.1 = Finset.univ ∧ g.collection = γ)
    (c : J → Shape J budget)
    [DecidablePred fun s : Shape J budget => s.1 = Finset.univ ∧ componentsOf rules s = c] :
    (∑ s ∈ Finset.univ.filter fun s : Shape J budget =>
        s.1 = Finset.univ ∧ componentsOf rules s = c,
      ∫⁻ q, ∫⁻ y, fullTerm rules cap Ψ s c q y
        ∂(Measure.pi fun j => shapeMeasure rules (c j))
        ∂(Measure.pi fun _ : Free c => priorityReference)) =
      ∫⁻ y, {y : Family rules c | Good rules cap c ∧ LocalRuns c y}.indicator
        (fun y => Ψ (slots c y)) y ∂(Measure.pi fun j => shapeMeasure rules (c j)) := by
  have := fun j => shapeMeasure_prob hp (c j)
  have hm : ∀ s, Measurable fun z : (Free c → ℝ) × Family rules c =>
      fullTerm rules cap Ψ s c z.1 z.2 := fun s =>
    (measurable_fullTerm hΨ cap s c).comp measurable_swap
  have hm' : ∀ s, Measurable fun q : Free c → ℝ => ∫⁻ y, fullTerm rules cap Ψ s c q y
      ∂(Measure.pi fun j => shapeMeasure rules (c j)) := fun s =>
    (hm s).lintegral_prod_right'
  rw [← lintegral_finsetSum _ fun s _ => hm' s]
  have h : ∀ q : Free c → ℝ,
      (∑ s ∈ Finset.univ.filter fun s : Shape J budget =>
          s.1 = Finset.univ ∧ componentsOf rules s = c,
        ∫⁻ y, fullTerm rules cap Ψ s c q y
          ∂(Measure.pi fun j => shapeMeasure rules (c j))) =
        ∫⁻ y, {y : Family rules c | Good rules cap c ∧ LocalRuns c y}.indicator
          (fun y => Ψ (slots c y)) y ∂(Measure.pi fun j => shapeMeasure rules (c j)) := by
    intro q
    rw [← lintegral_finsetSum]
    swap
    · exact fun s _ => (hm s).comp (measurable_const.prodMk measurable_id)
    refine lintegral_congr fun y => ?_
    unfold fullTerm
    rw [← Finset.mul_sum]
    by_cases h0 : {y : Family rules c | Good rules cap c ∧ LocalRuns c y}.indicator
        (fun y => Ψ (slots c y)) y = 0
    · rw [h0, zero_mul]
    have hy := Set.mem_of_indicator_ne_zero h0
    have hΨ0 : Ψ (slots c y) ≠ 0 := by rwa [Set.indicator_of_mem hy] at h0
    rw [sum_full_eq_one hy.1 y q hy.2 (hex _ hΨ0), mul_one]
  rw [lintegral_congr h, lintegral_const, measure_univ, mul_one]

omit hvalid in
/-- The collection reference integral, on the families of slots. -/
theorem lintegral_collection [DecidableEq (Shape J budget)]
    (hvalid : ∀ γ, Ψ γ ≠ 0 → Collection.Valid cap γ) :
    (∫⁻ γ, Ψ γ ∂collectionReference (rules := rules) (budget := budget) cap) =
      ∑ c : J → Shape J budget,
        ∫⁻ y, {y : Family rules c | Good rules cap c ∧ LocalRuns c y}.indicator
          (fun y => Ψ (slots c y)) y ∂(Measure.pi fun j => shapeMeasure rules (c j)) := by
  classical
  have := fun s : Shape J budget => shapeMeasure_prob hp s
  let T : J → Set (Hist.Word rules (budget := budget)) := fun j =>
    {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}
  let I : Set (Hist.Word rules (budget := budget)) := {g | g.IsHistory cap}
  have hT : ∀ j, MeasurableSet (T j) := fun j =>
    measurableSet_sigma fun s => MeasurableSet.const (j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k)
  have hI : MeasurableSet I := by
    have e : I = {g | g.Valid} ∩ {g | connected rules g.1.failures ∧
        g.1.1 = neighbourhood rules g.1.failures ∧ g.1.count ≤ cap} := rfl
    rw [e]
    exact measurableSet_valid.inter (measurableSet_sigma fun s => MeasurableSet.const
      (connected rules s.failures ∧ s.1 = neighbourhood rules s.failures ∧ s.count ≤ cap))
  let U : J → ∀ s : Shape J budget, Set (Data rules s) := fun j s =>
    if s = emptyShape then Set.univ else Sigma.mk s ⁻¹' (T j ∩ I)
  have hU : ∀ j s, MeasurableSet (U j s) := by
    intro j s
    simp only [U]
    split
    · exact MeasurableSet.univ
    · exact measurable_sigma_mk s ((hT j).inter hI)
  let κ : J → Shape J budget → Measure (Unit ⊕ Hist.Word rules (budget := budget)) :=
    fun j s => ((shapeMeasure rules s).restrict (U j s)).map (slot s)
  have hfac : ∀ j, Measure.dirac (Sum.inl ()) +
      ((historyReference (rules := rules) (budget := budget) cap).restrict (T j)).map
        Sum.inr = Measure.sum (κ j) := by
    intro j
    let F : Shape J budget → Measure (Unit ⊕ Hist.Word rules (budget := budget)) := fun s =>
      ((shapeMeasure rules s).restrict (Sigma.mk s ⁻¹' (T j ∩ I))).map
        (Sum.inr ∘ Sigma.mk s)
    have hF : ((historyReference (rules := rules) (budget := budget) cap).restrict
        (T j)).map Sum.inr = ∑ s, F s := by
      unfold historyReference
      rw [Measure.restrict_restrict (hT j), wordReference_eq,
        Measure.restrict_sum _ ((hT j).inter hI),
        Measure.map_sum measurable_inr.aemeasurable, Measure.sum_fintype]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Measure.restrict_map (measurable_sigma_mk s) ((hT j).inter hI),
        Measure.map_map measurable_inr (measurable_sigma_mk s)]
    have hκ : ∀ s, κ j s =
        (if s = emptyShape then Measure.dirac (Sum.inl ()) else 0) + F s := by
      intro s
      by_cases hs : s = emptyShape
      · have h0 : Sigma.mk s ⁻¹' (T j ∩ I) = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun x hx => ?_
          have hf : j ∈ s.failures := hx.1.1
          rw [mem_failures, hs, shapeWord_emptyShape] at hf
          exact List.not_mem_nil hf
        have e : (slot s : Data rules s → Unit ⊕ Hist.Word rules (budget := budget)) =
            fun _ => Sum.inl () := funext fun x => ite_eq_left hs
        simp only [κ, F, U, ite_eq_left hs, h0, Measure.restrict_univ, Measure.restrict_empty,
          Measure.map_zero, add_zero, e, Measure.map_const, measure_univ, one_smul]
      · have e : (slot s : Data rules s → Unit ⊕ Hist.Word rules (budget := budget)) =
            Sum.inr ∘ Sigma.mk s := funext fun x => ite_eq_right hs
        simp only [κ, F, U, ite_eq_right hs, zero_add, e]
    rw [hF, Measure.sum_fintype, Finset.sum_congr rfl fun s _ => hκ s,
      Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  have hpi : (Measure.pi fun j => Measure.dirac (Sum.inl ()) +
      ((historyReference (rules := rules) (budget := budget) cap).restrict (T j)).map
        Sum.inr) =
      Measure.sum fun c : J → Shape J budget =>
        ((Measure.pi fun j => shapeMeasure rules (c j)).restrict
          (Set.univ.pi fun j => U j (c j))).map (slots c) := by
    simp only [hfac]
    rw [pi_sum_measure κ]
    congr 1
    funext c
    have : ∀ j, SigmaFinite (((shapeMeasure rules (c j)).restrict (U j (c j))).map
        (slot (c j))) := fun j => inferInstance
    rw [Measure.restrict_pi_pi]
    exact (Measure.pi_map_pi (μ := fun j => (shapeMeasure rules (c j)).restrict (U j (c j)))
      fun j => (measurable_slot (c j)).aemeasurable).symm
  unfold collectionReference
  rw [setLIntegral_eq_of_support_subset (show Function.support Ψ ⊆
    {γ | Collection.Valid cap γ} from fun γ h => hvalid γ h)]
  change (∫⁻ γ, Ψ γ ∂Measure.pi fun j => Measure.dirac (Sum.inl ()) +
    ((historyReference (rules := rules) (budget := budget) cap).restrict (T j)).map
      Sum.inr) = _
  rw [hpi, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hUm : MeasurableSet (Set.univ.pi fun j => U j (c j)) :=
    .univ_pi fun j => hU j (c j)
  rw [lintegral_map hΨ (measurable_slots c), ← lintegral_indicator hUm]
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ y ∂Measure.pi fun j => shapeMeasure rules (c j), ∀ j,
      (∀ i, ((y j).2 i).getRight?.isSome = ((c j).2.2 i).2) ∧
        ∀ k, 0 ≤ priorityOf (c j) (y j).1 k ∧ priorityOf (c j) (y j).1 k ≤ 1 := by
    rw [ae_all_iff]
    exact fun j => (measurePreserving_eval (fun j => shapeMeasure rules (c j))
      j).quasiMeasurePreserving.ae (ae_shapeMeasure hp (c j))
  filter_upwards [hae] with y hy
  have hhist : ∀ j, c j ≠ emptyShape →
      (y j ∈ U j (c j) ↔ GoodSlot rules cap j (c j) ∧ Run (neighbours rules)
        (priorityOf (c j) (y j).1) (c j).1 (c j).1 (shapeWord (c j))) := by
    intro j hj
    have hval : Hist.Word.Valid (rules := rules) (budget := budget) ⟨c j, y j⟩ ↔ Run
        (neighbours rules) (priorityOf (c j) (y j).1) (c j).1 (c j).1 (shapeWord (c j)) := by
      rw [valid_iff]
      exact ⟨fun h => h.2.2, fun h => ⟨fun k _ => (hy j).2 k, (hy j).1, h⟩⟩
    simp only [U, ite_eq_right hj]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
      exact ⟨Or.inr ⟨h4, h5, h6, h1, h2⟩, hval.1 h3⟩
    · rintro ⟨h | ⟨h4, h5, h6, h1, h2⟩, hr⟩
      · exact absurd h hj
      · exact ⟨⟨h1, h2⟩, hval.2 hr, h4, h5, h6⟩
  have hempty : ∀ j, c j = emptyShape → y j ∈ U j (c j) ∧ GoodSlot rules cap j (c j) ∧
      Run (neighbours rules) (priorityOf (c j) (y j).1) (c j).1 (c j).1 (shapeWord (c j)) := by
    intro j hj
    refine ⟨?_, Or.inl hj, ?_⟩
    · simp only [U, ite_eq_left hj, Set.mem_univ]
    have h1 : (c j).1 = ∅ := congrArg Prod.fst hj
    have h2 : shapeWord (c j) = [] := by
      rw [hj]
      exact shapeWord_emptyShape
    rw [h2]
    exact h1
  by_cases h0 : Ψ (slots c y) = 0
  · have h1 : ∀ S : Set (Family rules c),
        S.indicator (fun y => Ψ (slots c y)) y = 0 := fun S =>
      Set.indicator_apply_eq_zero.2 fun _ => h0
    exact (h1 _).trans (h1 _).symm
  have hv := hvalid _ h0
  have hdis : Pairwise (Function.onFun Disjoint fun j => (c j).1) := by
    intro i j hij
    change Disjoint (c i).1 (c j).1
    by_cases hi : c i = emptyShape
    · rw [show (c i).1 = ∅ from congrArg Prod.fst hi]
      exact Finset.disjoint_empty_left _
    by_cases hj : c j = emptyShape
    · rw [show (c j).1 = ∅ from congrArg Prod.fst hj]
      exact Finset.disjoint_empty_right _
    exact hv.2 i j ⟨c i, y i⟩ ⟨c j, y j⟩ hij (ite_eq_right hi) (ite_eq_right hj)
  have hiff : y ∈ Set.univ.pi (fun j => U j (c j)) ↔
      y ∈ {y : Family rules c | Good rules cap c ∧ LocalRuns c y} := by
    rw [Set.mem_univ_pi]
    constructor
    · intro h
      have h' : ∀ j, GoodSlot rules cap j (c j) ∧ Run (neighbours rules)
          (priorityOf (c j) (y j).1) (c j).1 (c j).1 (shapeWord (c j)) := by
        intro j
        by_cases hj : c j = emptyShape
        · exact (hempty j hj).2
        · exact (hhist j hj).1 (h j)
      exact ⟨⟨fun j => (h' j).1, hdis⟩, fun j => (h' j).2⟩
    · intro h j
      by_cases hj : c j = emptyShape
      · exact (hempty j hj).1
      · exact (hhist j hj).2 ⟨h.1.1 j, h.2 j⟩
  by_cases h : y ∈ Set.univ.pi fun j => U j (c j)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.2 h'))]

/-- Full valid runs are distributed by the collection reference. -/
theorem lintegral_word_collection
    (hex : ∀ γ, Ψ γ ≠ 0 → ∃ g : Hist.Word rules (budget := budget),
      g.Valid ∧ g.1.1 = Finset.univ ∧ g.collection = γ) :
    (∫⁻ g in {g : Hist.Word rules (budget := budget) | g.Valid ∧ g.1.1 = Finset.univ},
        Ψ g.collection ∂wordReference) =
      ∫⁻ γ, Ψ γ ∂collectionReference (rules := rules) (budget := budget) cap := by
  classical
  rw [lintegral_collection hΨ cap hp hvalid, ← lintegral_indicator measurableSet_fullValid]
  have hm : Measurable (({g : Hist.Word rules (budget := budget) |
      g.Valid ∧ g.1.1 = Finset.univ}).indicator fun g => Ψ g.collection) :=
    (hΨ.comp measurable_collection).indicator measurableSet_fullValid
  rw [wordReference_eq, lintegral_sum_measure, tsum_fintype]
  have hs : ∀ s : Shape J budget,
      (∫⁻ g, ({g : Hist.Word rules (budget := budget) |
          g.Valid ∧ g.1.1 = Finset.univ}).indicator (fun g => Ψ g.collection) g
          ∂(shapeMeasure rules s).map (Sigma.mk s)) =
        if s.1 = Finset.univ then
          ∫⁻ q, ∫⁻ y, fullTerm rules cap Ψ s (componentsOf rules s) q y
            ∂(Measure.pi fun j => shapeMeasure rules (componentsOf rules s j))
            ∂(Measure.pi fun _ : Free (componentsOf rules s) => priorityReference)
        else 0 := by
    intro s
    rw [lintegral_map hm (measurable_sigma_mk s)]
    split_ifs with h
    swap
    · refine (lintegral_congr fun x => ?_).trans lintegral_zero
      exact Set.indicator_of_notMem (fun h' => h h'.2) _
    rw [← lintegral_full_shape hΨ cap hp hvalid s h]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_shapeMeasure hp s] with x hx
    have hrun : Run (neighbours rules) (priorityOf s x.1) s.1 s.1 (shapeWord s) ↔
        Run (neighbours rules) (priorityOf s x.1) Finset.univ Finset.univ (shapeWord s) := by
      generalize priorityOf s x.1 = p
      rw [h]
    have hiff : (⟨s, x⟩ : Hist.Word rules (budget := budget)) ∈
        {g : Hist.Word rules (budget := budget) | g.Valid ∧ g.1.1 = Finset.univ} ↔
        x ∈ {x : Data rules s | Run (neighbours rules) (priorityOf s x.1) Finset.univ
          Finset.univ (shapeWord s)} := by
      change (_ ∧ s.1 = Finset.univ) ↔ _
      rw [valid_iff]
      change ((∀ j ∈ s.1, 0 ≤ priorityOf s x.1 j ∧ priorityOf s x.1 j ≤ 1) ∧
        (∀ i, (x.2 i).getRight?.isSome = (s.2.2 i).2) ∧
        Run (neighbours rules) (priorityOf s x.1) s.1 s.1 (shapeWord s)) ∧ s.1 = Finset.univ ↔
        Run (neighbours rules) (priorityOf s x.1) Finset.univ Finset.univ (shapeWord s)
      exact ⟨fun h' => hrun.1 h'.1.2.2,
        fun h' => ⟨⟨fun j _ => hx.2 j, hx.1, hrun.2 h'⟩, h⟩⟩
    by_cases h' : x ∈ {x : Data rules s | Run (neighbours rules) (priorityOf s x.1) Finset.univ
        Finset.univ (shapeWord s)}
    · rw [Set.indicator_of_mem (hiff.2 h'), Set.indicator_of_mem h']
    · rw [Set.indicator_of_notMem (fun k => h' (hiff.1 k)), Set.indicator_of_notMem h']
  rw [Finset.sum_congr rfl fun s _ => hs s, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun s : Shape J budget => s.1 = Finset.univ)
    (componentsOf rules)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter, ← sum_full_fiber hΨ cap hp hvalid hex c]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h := (Finset.mem_filter.1 hs).2.2
  subst h
  rfl

end Integral

end SigmaModel.HistoryForcedLast
