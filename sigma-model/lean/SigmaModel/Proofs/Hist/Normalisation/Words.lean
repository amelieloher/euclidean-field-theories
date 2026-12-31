module

public import SigmaModel.Defs.Hist.Words
public import SigmaModel.Proofs.Hist.Normalisation.Cases

/-!
# Measurability of words and collections

For HistoryNormalisation (P2:L1789–1798, L1876–1878). The rules are arbitrary; only
measurability of the inverse marked maps is used.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryNormalisation

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

omit [Fintype J] [LinearOrder J] in
theorem measurable_inverseStep
    (hm : ∀ j, Measurable fun r : (rules j).Mark × State X Y n =>
      ((rules j).map r.1).symm r.2) (j : J) :
    Measurable fun p : (Unit ⊕ (rules j).Mark) × State X Y n =>
      (attemptMap (⟨j, p.1.getRight?⟩ : Attempt rules)).symm p.2 := by
  refine measurable_sum_prod ?_ ?_
  · exact measurable_snd
  · exact hm j

omit [Fintype J] [LinearOrder J] in
/-- Every partial inverse word of a fixed shape is measurable in marks and endpoint. -/
theorem measurable_inverseFold
    (hm : ∀ j, Measurable fun r : (rules j).Mark × State X Y n =>
      ((rules j).map r.1).symm r.2)
    (s : Shape J budget) (l : List (Fin s.2.1.val)) :
    Measurable fun p : ((s.1 → ℝ) × Marks rules s) × State X Y n =>
      l.foldr (fun i z => (attemptMap (Word.attempt (⟨s, p.1⟩ : Word rules
        (budget := budget)) i)).symm z) p.2 := by
  refine measurable_foldr (F := fun (i : Fin s.2.1.val)
    (q : (((s.1 → ℝ) × Marks rules s) × State X Y n) × State X Y n) =>
      (attemptMap (⟨(s.2.2 i).1, (q.1.1.2 i).getRight?⟩ : Attempt rules)).symm q.2)
    (fun i => ?_) l measurable_snd
  have h : Measurable fun q : (((s.1 → ℝ) × Marks rules s) × State X Y n) × State X Y n =>
      q.1.1.2 i :=
    (measurable_pi_apply (X := fun i => Unit ⊕ (rules (s.2.2 i).1).Mark) i).comp
      (measurable_snd.comp (measurable_fst.comp measurable_fst))
  exact (measurable_inverseStep hm (s.2.2 i).1).comp (h.prodMk measurable_snd)

omit [Fintype J] [LinearOrder J] in
theorem preTest_eq_foldr (g : Word rules (budget := budget)) (r : State X Y n) (k : ℕ) :
    (g.attempts.drop k).reverse.foldl (fun z a => (attemptMap a).symm z) r =
      ((List.finRange g.1.2.1.val).drop k).foldr
        (fun i z => (attemptMap (g.attempt i)).symm z) r := by
  rw [List.foldl_reverse, Word.attempts, List.ofFn_eq_map, ← List.map_drop, List.foldr_map]

omit [Fintype J] [LinearOrder J] in
theorem undo_eq_foldr (g : Word rules (budget := budget)) (r : State X Y n) :
    g.undo r = (List.finRange g.1.2.1.val).foldr
      (fun i z => (attemptMap (g.attempt i)).symm z) r :=
  preTest_eq_foldr g r 0

omit [LinearOrder J] in
theorem measurable_wordUndo
    (hm : ∀ j, Measurable fun r : (rules j).Mark × State X Y n =>
      ((rules j).map r.1).symm r.2) :
    Measurable fun p : Word rules (budget := budget) × State X Y n => p.1.undo p.2 := by
  refine measurable_sigma_prod fun s => ?_
  simp only [undo_eq_foldr]
  exact measurable_inverseFold hm s _

omit [Fintype J] [LinearOrder J] in
theorem measurableSet_shape (P : Shape J budget → Prop) :
    MeasurableSet {g : Word rules (budget := budget) | P g.1} := by
  refine MeasurableSpace.measurableSet_iInf.2 fun s => ?_
  change MeasurableSet {_w : (s.1 → ℝ) × Marks rules s | P s}
  exact MeasurableSet.const _

/-- The pending set after `k` attempts, read from labels and success flags. -/
@[expose] noncomputable def pendingOf (rules : J → MoveRule X Y B block obsBlock n)
    (s : Shape J budget) (b : Fin s.2.1.val → Bool) (k : ℕ) : Finset J :=
  ((List.ofFn fun i => ((s.2.2 i).1, b i)).take k).foldl
    (fun A a => if a.2 then A ∪ (neighbours rules a.1 ∩ s.1) else A.erase a.1) s.1

theorem pending_eq_pendingOf (s : Shape J budget) (w : (s.1 → ℝ) × Marks rules s) (k : ℕ) :
    Word.pending (⟨s, w⟩ : Word rules (budget := budget)) k =
      pendingOf rules s (fun i => (w.2 i).isRight) k := by
  have h : (List.ofFn fun i => ((s.2.2 i).1, (w.2 i).isRight)) =
      (Word.attempts (⟨s, w⟩ : Word rules (budget := budget))).map
        (fun a => (a.1, a.2.isSome)) := by
    rw [Word.attempts, List.map_ofFn]
    congr 1
    funext i
    refine Prod.ext rfl ?_
    change (w.2 i).isRight = (w.2 i).getRight?.isSome
    cases w.2 i <;> rfl
  rw [pendingOf, h, ← List.map_take, List.foldl_map, Word.pending]
  congr 1
  funext A a
  obtain ⟨j, m⟩ := a
  cases m <;> rfl

theorem measurableSet_valid :
    MeasurableSet {g : Word rules (budget := budget) | g.Valid} := by
  refine MeasurableSpace.measurableSet_iInf.2 fun s => ?_
  change MeasurableSet {w : (s.1 → ℝ) × Marks rules s |
    Word.Valid (⟨s, w⟩ : Word rules (budget := budget))}
  have hpri : ∀ j : J, Measurable fun w : (s.1 → ℝ) × Marks rules s =>
      Word.priority (⟨s, w⟩ : Word rules (budget := budget)) j := by
    intro j
    by_cases h : j ∈ s.1
    · simp only [Word.priority, h, ↓reduceDIte]
      exact (measurable_pi_apply (X := fun _ : s.1 => ℝ) ⟨j, h⟩).comp measurable_fst
    · simp only [Word.priority, h, ↓reduceDIte]
      exact measurable_const
  have hflag : ∀ i : Fin s.2.1.val,
      Measurable fun w : (s.1 → ℝ) × Marks rules s => (w.2 i).isRight := by
    intro i
    have h : Measurable (Sum.isRight : Unit ⊕ (rules (s.2.2 i).1).Mark → Bool) := by
      have e : (Sum.isRight : Unit ⊕ (rules (s.2.2 i).1).Mark → Bool) =
          Sum.elim (fun _ => false) (fun _ => true) := by
        funext x
        cases x <;> rfl
      rw [e]
      exact measurable_const.sumElim measurable_const
    exact h.comp ((measurable_pi_apply i).comp measurable_snd)
  have hb : ∀ b : Fin s.2.1.val → Bool,
      MeasurableSet {w : (s.1 → ℝ) × Marks rules s | (fun i => (w.2 i).isRight) = b} := by
    intro b
    have e : {w : (s.1 → ℝ) × Marks rules s | (fun i => (w.2 i).isRight) = b} =
        ⋂ i, {w | (w.2 i).isRight = b i} := by
      ext w
      simp [funext_iff]
    rw [e]
    exact MeasurableSet.iInter fun i => hflag i (measurableSet_singleton (b i))
  have h1 : MeasurableSet {w : (s.1 → ℝ) × Marks rules s | ∀ j ∈ s.1,
      0 ≤ Word.priority (⟨s, w⟩ : Word rules (budget := budget)) j ∧
        Word.priority (⟨s, w⟩ : Word rules (budget := budget)) j ≤ 1} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_le measurable_const (hpri j)).inter
      (measurableSet_le (hpri j) measurable_const)
  have h2 : ∀ b : Fin s.2.1.val → Bool,
      MeasurableSet {w : (s.1 → ℝ) × Marks rules s | ∀ i : Fin s.2.1.val,
        (s.2.2 i).1 ∈ pendingOf rules s b i.val ∧ b i = (s.2.2 i).2 ∧
          ∀ k ∈ pendingOf rules s b i.val,
            Word.priority (⟨s, w⟩ : Word rules (budget := budget)) (s.2.2 i).1 <
                Word.priority (⟨s, w⟩ : Word rules (budget := budget)) k ∨
              (Word.priority (⟨s, w⟩ : Word rules (budget := budget)) (s.2.2 i).1 =
                Word.priority (⟨s, w⟩ : Word rules (budget := budget)) k ∧
                (s.2.2 i).1 ≤ k)} := by
    intro b
    refine measurableSet_setOfPred.2 (Measurable.forall fun i => ?_)
    refine measurable_const.and (measurable_const.and (Measurable.forall fun k => ?_))
    refine measurable_const.imp (Measurable.or ?_ ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_lt (hpri _) (hpri k))
    · exact (measurableSet_setOfPred.1 (measurableSet_eq_fun (hpri _) (hpri k))).and
        measurable_const
  have h := h1.inter (measurableSet_of_cases
    (fun w : (s.1 → ℝ) × Marks rules s => fun i => (w.2 i).isRight) hb
    (p := fun b w => (∀ i : Fin s.2.1.val,
        (s.2.2 i).1 ∈ pendingOf rules s b i.val ∧ b i = (s.2.2 i).2 ∧
          ∀ k ∈ pendingOf rules s b i.val,
            Word.priority (⟨s, w⟩ : Word rules (budget := budget)) (s.2.2 i).1 <
                Word.priority (⟨s, w⟩ : Word rules (budget := budget)) k ∨
              (Word.priority (⟨s, w⟩ : Word rules (budget := budget)) (s.2.2 i).1 =
                Word.priority (⟨s, w⟩ : Word rules (budget := budget)) k ∧
                (s.2.2 i).1 ≤ k)) ∧ pendingOf rules s b s.2.1.val = ∅)
    fun b => (h2 b).inter (MeasurableSet.const _))
  convert h using 1
  ext w
  have hsome : ∀ i, (Word.attempt (⟨s, w⟩ : Word rules (budget := budget)) i).2.isSome =
      (w.2 i).isRight := by
    intro i
    change (w.2 i).getRight?.isSome = (w.2 i).isRight
    cases w.2 i <;> rfl
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Word.Valid, pending_eq_pendingOf, hsome]
  rfl

theorem measurableSet_isHistory (cap : ℕ) :
    MeasurableSet {g : Word rules (budget := budget) | g.IsHistory cap} :=
  measurableSet_valid.inter (measurableSet_shape fun s =>
    connected rules s.failures ∧ s.1 = neighbourhood rules s.failures ∧ s.count ≤ cap)

omit [Fintype J] [LinearOrder J] in
/-- A slot is measurable when it is empty or carries a word of a measurable set. -/
theorem measurableSet_slot {S : Set (Word rules (budget := budget))} (hS : MeasurableSet S) :
    MeasurableSet {x : Unit ⊕ Word rules (budget := budget) | ∀ g, x = Sum.inr g → g ∈ S} := by
  refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
  · have : Sum.inl ⁻¹' {x : Unit ⊕ Word rules (budget := budget) |
        ∀ g, x = Sum.inr g → g ∈ S} = Set.univ := by
      ext u
      simp
    rw [this]
    exact MeasurableSet.univ
  · have : Sum.inr ⁻¹' {x : Unit ⊕ Word rules (budget := budget) |
        ∀ g, x = Sum.inr g → g ∈ S} = S := by
      ext g
      simp
    rw [this]
    exact hS

theorem measurableSet_collectionValid (cap : ℕ) :
    MeasurableSet {γ : Collection rules budget | Collection.Valid cap γ} := by
  have h1 : MeasurableSet {γ : Collection rules budget | ∀ j g, γ j = Sum.inr g →
      g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := by
    simp only [Set.ofPred_forall (ι := J)]
    refine MeasurableSet.iInter fun j => ?_
    have h := measurableSet_slot (rules := rules) (budget := budget)
      ((measurableSet_isHistory cap).inter
        (measurableSet_shape fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k))
    exact measurable_pi_apply (X := fun _ : J => Unit ⊕ Word rules (budget := budget)) j h
  have hsh : ∀ (j : J) (s : Shape J budget), MeasurableSet {γ : Collection rules budget |
      ∃ g, γ j = Sum.inr g ∧ g.1 = s} := by
    intro j s
    have h : MeasurableSet {x : Unit ⊕ Word rules (budget := budget) |
        ∃ g, x = Sum.inr g ∧ g.1 = s} := by
      have e : {x : Unit ⊕ Word rules (budget := budget) | ∃ g, x = Sum.inr g ∧ g.1 = s} =
          Sum.inr '' {g : Word rules (budget := budget) | g.1 = s} := by
        ext x
        constructor
        · rintro ⟨g, rfl, hg⟩
          exact ⟨g, hg, rfl⟩
        · rintro ⟨g, hg, rfl⟩
          exact ⟨g, rfl, hg⟩
      rw [e]
      exact (measurableSet_shape fun t => t = s).inr_image
    exact measurable_pi_apply (X := fun _ : J => Unit ⊕ Word rules (budget := budget)) j h
  have h2 : MeasurableSet {γ : Collection rules budget | ∀ j k g h, j ≠ k →
      γ j = Sum.inr g → γ k = Sum.inr h → g.compatible h} := by
    have e : {γ : Collection rules budget | ∀ j k g h, j ≠ k →
        γ j = Sum.inr g → γ k = Sum.inr h → g.compatible h} =
        ⋂ (j : J) (k : J) (s : Shape J budget) (t : Shape J budget)
          (_ : j ≠ k ∧ ¬Disjoint s.1 t.1),
          ({γ : Collection rules budget | ∃ g, γ j = Sum.inr g ∧ g.1 = s} ∩
            {γ | ∃ g, γ k = Sum.inr g ∧ g.1 = t})ᶜ := by
      ext γ
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro h j k s t ⟨hjk, hd⟩ ⟨⟨g, hg, rfl⟩, g', hg', rfl⟩
        exact hd (h j k g g' hjk hg hg')
      · intro h j k g g' hjk hg hg'
        by_contra hd
        exact h j k g.1 g'.1 ⟨hjk, hd⟩ ⟨⟨g, hg, rfl⟩, g', hg', rfl⟩
    rw [e]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun s => MeasurableSet.iInter fun t =>
        MeasurableSet.iInter fun _ => ((hsh j s).inter (hsh k t)).compl
  exact h1.inter h2

theorem measurable_collectionUndo
    (hm : ∀ j, Measurable fun r : (rules j).Mark × State X Y n =>
      ((rules j).map r.1).symm r.2) :
    Measurable fun p : State X Y n × Collection rules budget =>
      Collection.undo p.2 p.1 := by
  let F : (Unit ⊕ Word rules (budget := budget)) × State X Y n → State X Y n :=
    fun q => Sum.elim (fun _ => q.2) (fun g => g.undo q.2) q.1
  have hF : Measurable F := measurable_sum_prod measurable_snd (measurable_wordUndo hm)
  have e : (fun p : State X Y n × Collection rules budget => Collection.undo p.2 p.1) =
      fun p => (members p.2).sort.foldl (fun z j => F (p.2 j, z)) p.1 := by
    funext p
    rw [Collection.undo, memberList, List.foldl_filterMap]
    congr 1
    funext z j
    simp only [F]
    cases p.2 j <;> rfl
  rw [e]
  refine measurable_of_cases (fun p : State X Y n × Collection rules budget => members p.2)
    (fun M => ?_) (f := fun M p => M.sort.foldl (fun z j => F (p.2 j, z)) p.1) fun M => ?_
  · have hr : Measurable (Sum.isRight : Unit ⊕ Word rules (budget := budget) → Bool) := by
      have e : (Sum.isRight : Unit ⊕ Word rules (budget := budget) → Bool) =
          Sum.elim (fun _ => false) (fun _ => true) := by
        funext x
        cases x <;> rfl
      rw [e]
      exact measurable_const.sumElim measurable_const
    have e : {p : State X Y n × Collection rules budget | members p.2 = M} =
        ⋂ j, {p | (p.2 j).isRight = decide (j ∈ M)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, members,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun j => by
        cases (p.2 j).isRight <;> simp
    rw [e]
    exact MeasurableSet.iInter fun j =>
      (hr.comp ((measurable_pi_apply j).comp measurable_snd)) (measurableSet_singleton _)
  · exact measurable_foldl (F := fun j (q : (State X Y n × Collection rules budget) ×
      State X Y n) => F (q.1.2 j, q.2))
      (fun j => hF.comp ((((measurable_pi_apply j).comp
        (measurable_snd.comp measurable_fst))).prodMk measurable_snd)) M.sort measurable_fst

end SigmaModel.HistoryNormalisation
