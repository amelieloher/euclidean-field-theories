module

public import SigmaModel.Proofs.Hist.SelectedMarks.Paths
public import SigmaModel.Proofs.Hist.SelectedMarks.Marks

/-!
# Words: measurability and the integrand (P2:L1823–1837, L1931–1947)

The word space is a disjoint union over finite shapes. On each shape the attempt labels, hence
the attempt indices, are fixed; only the success flags read off the marks vary. This gives the
measurability of the validity and request events, of the recorded marks and of the forward
density. On a valid complete word which meets the request the density times the test function
is the recursive integrand `tail`.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySelectedMarks

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
/-- A function of a second argument and a word is measurable if it is so on every shape. -/
theorem measurable_word {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : β × d.Word → γ}
    (h : ∀ s : Shape J d.budget, Measurable fun p : β × ((s.1 → ℝ) × Marks d.rules s) =>
      f (p.1, ⟨s, p.2⟩)) : Measurable f := by
  have h' : Measurable (f ∘ Prod.swap) :=
    MovesMixture.measurable_sigma_prod
      (α := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s)
      (f := f ∘ Prod.swap) fun s => (h s).comp measurable_swap
  exact h'.comp measurable_swap

/-- The index of the attempt at position `k` in a word of shape `s`. -/
def shapeIndex (s : Shape J d.budget) (k : Fin s.2.1.val) : J × ℕ :=
  ((s.2.2 k).1, ((List.ofFn fun i => (s.2.2 i).1).take k.val).count (s.2.2 k).1 + 1)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem index_eq_shapeIndex (g : d.Word) (k : Fin g.1.2.1.val) :
    d.index g k = shapeIndex d g.1 k := by
  have h : (List.ofFn fun i => (g.1.2.2 i).1) = g.attempts.map Sigma.fst := by
    rw [Word.attempts, List.map_ofFn]
    rfl
  unfold shapeIndex StepData.index
  refine Prod.ext rfl (congrArg (· + 1) ?_)
  rw [h, ← List.map_take, List.count_eq_countP, List.countP_map,
    ← List.countP_eq_length_filter]
  refine List.countP_congr fun a _ => ?_
  exact decide_eq_true_iff.trans beq_iff_eq.symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem index_eq_idx (g : d.Word) (k : ℕ) (h : k < g.attempts.length)
    (h' : k < g.1.2.1.val) : d.index g ⟨k, h'⟩ = idx d 0 g.attempts k h := by
  have ha : getElem g.attempts k h = g.attempt ⟨k, h'⟩ := by simp [Word.attempts]
  unfold StepData.index idx hits
  rw [ha]
  simp

/-- The success flags of the marks of a word. -/
def flags {s : Shape J d.budget} (mk : Marks d.rules s) (k : Fin s.2.1.val) : Bool :=
  (mk k).getRight?.isSome

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem measurable_flags (s : Shape J d.budget) :
    Measurable (flags d : Marks d.rules s → Fin s.2.1.val → Bool) := by
  refine Measurable.of_eval fun k => ?_
  have h : Measurable fun z : Unit ⊕ (d.rules (s.2.2 k).1).Mark => z.getRight?.isSome :=
    measurable_fun_sum (measurable_const : Measurable fun _ : Unit => false)
      (measurable_const : Measurable fun _ : (d.rules (s.2.2 k).1).Mark => true)
  exact h.comp (measurable_pi_apply k)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_requested {t : ℕ} (q : Request (J := J) t) :
    MeasurableSet {z : State X Y n × d.Word | d.requested q z.2} := by
  have h : Measurable fun z : Unit × d.Word => d.requested q z.2 := by
    refine measurable_word d fun s => ?_
    have he : (fun p : Unit × ((s.1 → ℝ) × Marks d.rules s) => d.requested q ⟨s, p.2⟩) =
        (fun σ : Fin s.2.1.val → Bool => ∀ i, ∃ k, shapeIndex d s k = q i ∧ σ k = true) ∘
          fun p => flags d p.2.2 := by
      funext p
      refine propext (forall_congr' fun i => exists_congr fun k => ?_)
      rw [index_eq_shapeIndex]
      rfl
    rw [he]
    exact (measurable_of_countable _).comp
      ((measurable_flags d s).comp (measurable_snd.comp measurable_snd))
  exact (h.comp (measurable_const.prodMk measurable_snd :
    Measurable fun z : State X Y n × d.Word => ((), z.2))).setOf

/-- The validity condition of a word of shape `s` with success flags `σ`. -/
def ValidAt (s : Shape J d.budget) (σ : Fin s.2.1.val → Bool) (pr : J → ℝ) : Prop :=
  let pend : ℕ → Finset J := fun k =>
    ((List.ofFn fun i => ((s.2.2 i).1, σ i)).take k).foldl
      (fun A p => if p.2 then A ∪ (neighbours d.rules p.1 ∩ s.1) else A.erase p.1) s.1
  (∀ j ∈ s.1, 0 ≤ pr j ∧ pr j ≤ 1) ∧
  (∀ i : Fin s.2.1.val, (s.2.2 i).1 ∈ pend i.val ∧ σ i = (s.2.2 i).2 ∧
    ∀ k ∈ pend i.val, pr (s.2.2 i).1 < pr k ∨ (pr (s.2.2 i).1 = pr k ∧ (s.2.2 i).1 ≤ k)) ∧
  pend s.2.1.val = ∅

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_eq_flags (g : d.Word) (k : ℕ) :
    g.pending k = ((List.ofFn fun i => ((g.1.2.2 i).1, flags d g.2.2 i)).take k).foldl
      (fun A p => if p.2 then A ∪ (neighbours d.rules p.1 ∩ g.1.1) else A.erase p.1) g.1.1 := by
  have h : (List.ofFn fun i => ((g.1.2.2 i).1, flags d g.2.2 i)) =
      g.attempts.map fun a => (a.1, a.2.isSome) := by
    rw [Word.attempts, List.map_ofFn]
    rfl
  rw [h, ← List.map_take, List.foldl_map]
  unfold Word.pending
  congr 1
  funext A a
  obtain ⟨j, o⟩ := a
  cases o <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem valid_iff (g : d.Word) : g.Valid ↔ ValidAt d g.1 (flags d g.2.2) g.priority := by
  unfold Word.Valid ValidAt
  simp only [pending_eq_flags d g]
  exact Iff.rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_validAt (s : Shape J d.budget) (σ : Fin s.2.1.val → Bool) :
    MeasurableSet {u : s.1 → ℝ | ValidAt d s σ
      (fun j => if h : j ∈ s.1 then u ⟨j, h⟩ else 0)} := by
  have hpr : ∀ j : J, Measurable fun u : s.1 → ℝ => if h : j ∈ s.1 then u ⟨j, h⟩ else 0 := by
    intro j
    by_cases h : j ∈ s.1
    · simp only [dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [dite_eq_right h]
      exact measurable_const
  set pr : J → (s.1 → ℝ) → ℝ := fun j u => if h : j ∈ s.1 then u ⟨j, h⟩ else 0 with hdef
  set pend : ℕ → Finset J := fun k =>
    ((List.ofFn fun i => ((s.2.2 i).1, σ i)).take k).foldl
      (fun A p => if p.2 then A ∪ (neighbours d.rules p.1 ∩ s.1) else A.erase p.1) s.1
  have h1 : MeasurableSet {u : s.1 → ℝ | ∀ j ∈ s.1, 0 ≤ pr j u ∧ pr j u ≤ 1} := by
    have he : {u : s.1 → ℝ | ∀ j ∈ s.1, 0 ≤ pr j u ∧ pr j u ≤ 1} =
        ⋂ j ∈ s.1, {u | 0 ≤ pr j u} ∩ {u | pr j u ≤ 1} := by
      ext u
      simp only [Set.mem_iInter]
      rfl
    rw [he]
    exact Finset.measurableSet_biInter _ fun j _ =>
      (measurableSet_le measurable_const (hpr j)).inter
        (measurableSet_le (hpr j) measurable_const)
  have h2 : ∀ i : Fin s.2.1.val, MeasurableSet {u : s.1 → ℝ |
      ∀ k ∈ pend i.val, pr (s.2.2 i).1 u < pr k u ∨
        (pr (s.2.2 i).1 u = pr k u ∧ (s.2.2 i).1 ≤ k)} := by
    intro i
    have he : {u : s.1 → ℝ | ∀ k ∈ pend i.val, pr (s.2.2 i).1 u < pr k u ∨
          (pr (s.2.2 i).1 u = pr k u ∧ (s.2.2 i).1 ≤ k)} =
        ⋂ k ∈ pend i.val, {u | pr (s.2.2 i).1 u < pr k u} ∪
          ({u | pr (s.2.2 i).1 u = pr k u} ∩ {_u | (s.2.2 i).1 ≤ k}) := by
      ext u
      simp only [Set.mem_iInter]
      rfl
    rw [he]
    exact Finset.measurableSet_biInter _ fun k _ =>
      (measurableSet_lt (hpr _) (hpr k)).union
        ((measurableSet_eq_fun (hpr _) (hpr k)).inter (MeasurableSet.const _))
  have h3 : MeasurableSet {u : s.1 → ℝ | ∀ i : Fin s.2.1.val,
      (s.2.2 i).1 ∈ pend i.val ∧ σ i = (s.2.2 i).2 ∧
        ∀ k ∈ pend i.val, pr (s.2.2 i).1 u < pr k u ∨
          (pr (s.2.2 i).1 u = pr k u ∧ (s.2.2 i).1 ≤ k)} := by
    have he : {u : s.1 → ℝ | ∀ i : Fin s.2.1.val,
          (s.2.2 i).1 ∈ pend i.val ∧ σ i = (s.2.2 i).2 ∧
            ∀ k ∈ pend i.val, pr (s.2.2 i).1 u < pr k u ∨
              (pr (s.2.2 i).1 u = pr k u ∧ (s.2.2 i).1 ≤ k)} =
        ⋂ i : Fin s.2.1.val, {_u | (s.2.2 i).1 ∈ pend i.val} ∩ ({_u | σ i = (s.2.2 i).2} ∩
          {u | ∀ k ∈ pend i.val, pr (s.2.2 i).1 u < pr k u ∨
            (pr (s.2.2 i).1 u = pr k u ∧ (s.2.2 i).1 ≤ k)}) := by
      ext u
      simp only [Set.mem_iInter]
      rfl
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (h2 i))
  exact h1.inter (h3.inter (MeasurableSet.const (pend s.2.1.val = ∅)))

/-- The complete valid words. -/
def complete : Set d.Word := {g | g.Valid ∧ g.1.1 = Finset.univ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_complete : MeasurableSet (complete d) := by
  refine (MovesMixture.measurableSet_sigma_iff
    (α := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s)).2 fun s => ?_
  have he : Sigma.mk s ⁻¹' complete d =
      (⋃ σ : Fin s.2.1.val → Bool, (fun u => flags d u.2) ⁻¹' {σ} ∩
        Prod.fst ⁻¹' {u | ValidAt d s σ (fun j => if h : j ∈ s.1 then u ⟨j, h⟩ else 0)}) ∩
      {_u | s.1 = Finset.univ} := by
    ext u
    have hv := valid_iff d ⟨s, u⟩
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Set.mem_iUnion.2 ⟨flags d u.2, rfl, hv.1 h1⟩, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨σ, hσ, h3⟩ := Set.mem_iUnion.1 h1
      have hσ' : flags d u.2 = σ := hσ
      subst hσ'
      exact ⟨hv.2 h3, h2⟩
  rw [he]
  refine MeasurableSet.inter (MeasurableSet.iUnion fun σ => ?_) (MeasurableSet.const _)
  exact (((measurable_flags d s).comp measurable_snd) (measurableSet_singleton σ)).inter
    (measurable_fst (measurableSet_validAt d s σ))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_readRequest (p : J × ℕ) :
    Measurable fun z : Unit × d.Word => d.readRequest p z.2 := by
  refine measurable_word d fun s => ?_
  have he : ∀ w : Unit × ((s.1 → ℝ) × Marks d.rules s),
      (List.finRange s.2.1.val).find? (fun i => d.index (⟨s, w.2⟩ : d.Word) i = p) =
        (List.finRange s.2.1.val).find? (fun i => shapeIndex d s i = p) := by
    intro w
    have h : ∀ i : Fin s.2.1.val, d.index (⟨s, w.2⟩ : d.Word) i = shapeIndex d s i :=
      fun i => index_eq_shapeIndex d (⟨s, w.2⟩ : d.Word) i
    simp only [h]
  cases hf : (List.finRange s.2.1.val).find? (fun i => shapeIndex d s i = p) with
  | none =>
    have h : (fun w : Unit × ((s.1 → ℝ) × Marks d.rules s) => d.readRequest p ⟨s, w.2⟩) =
        fun _ => ⟨p.1, Sum.inl ()⟩ := by
      funext w
      unfold StepData.readRequest
      rw [(he w).trans hf]
    rw [h]
    exact measurable_const
  | some i =>
    have h : (fun w : Unit × ((s.1 → ℝ) × Marks d.rules s) => d.readRequest p ⟨s, w.2⟩) =
        fun w => ⟨(s.2.2 i).1, w.2.2 i⟩ := by
      funext w
      unfold StepData.readRequest
      rw [(he w).trans hf]
    rw [h]
    exact (measurable_tagged d (s.2.2 i).1).comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_read {t : ℕ} (q : Request (J := J) t) :
    Measurable fun z : State X Y n × d.Word => (z.1, fun i => d.readRequest (q i) z.2) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
  exact (measurable_readRequest d (q i)).comp (measurable_const.prodMk measurable_snd :
    Measurable fun z : State X Y n × d.Word => ((), z.2))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem forwardDensity_eq_prod (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (r : State X Y n) (g : d.Word) :
    ENNReal.ofReal (d.forwardDensity F r g) = ∏ i : Fin g.1.2.1.val,
      fac d F (runState r (g.attempts.take i.val)) (d.index g i) (g.attempt i) := by
  have hpass : ∀ j x, 0 ≤ (d.rules j).pass x := fun j x => ((hd j).2.2.2.2.2.2.2.1 x).1
  have hfail : ∀ j w, 0 ≤ (d.rules j).fail w := fun j => (hd j).2.2.2.2.2.2.2.2.1
  unfold StepData.forwardDensity
  rw [ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    unfold fac
    dsimp only
    split
    · split <;> simp
    · cases (g.attempt i).2 <;> rfl
  · intro i _
    dsimp only
    split
    · split <;> norm_num
    · cases (g.attempt i).2
      · exact hpass _ _
      · exact hfail _ _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_forwardDensity (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ)) :
    Measurable fun z : State X Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity F z.1 z.2) := by
  simp only [forwardDensity_eq_prod d hd]
  refine measurable_word d fun s => ?_
  have hmark : ∀ k : Fin s.2.1.val,
      Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) => p.2.2 k :=
    fun k => (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hrun : ∀ k ≤ s.2.1.val,
      Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
        runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take k) := by
    intro k hk
    induction k with
    | zero => exact measurable_fst
    | succ k ih =>
      have hk' : k < s.2.1.val := hk
      have he : ∀ p : State X Y n × ((s.1 → ℝ) × Marks d.rules s),
          runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take (k + 1)) =
            attemptMap (att d (s.2.2 ⟨k, hk'⟩).1 (p.2.2 ⟨k, hk'⟩))
              (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take k)) := by
        intro p
        have hl : k < (Word.attempts (⟨s, p.2⟩ : d.Word)).length := by
          simpa [Word.attempts] using hk'
        have ha : getElem (Word.attempts (⟨s, p.2⟩ : d.Word)) k hl =
            att d (s.2.2 ⟨k, hk'⟩).1 (p.2.2 ⟨k, hk'⟩) := by
          simp only [Word.attempts, List.getElem_ofFn]
          rfl
        rw [List.take_succ_eq_append_getElem hl, ha]
        simp only [runState, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [he]
      exact (measurable_step d hd _).comp ((ih hk'.le).prodMk (hmark ⟨k, hk'⟩))
  change Measurable fun p : State X Y n × ((s.1 → ℝ) × Marks d.rules s) =>
    ∏ i : Fin s.2.1.val,
      fac d F (runState p.1 ((Word.attempts (⟨s, p.2⟩ : d.Word)).take i.val))
        (d.index (⟨s, p.2⟩ : d.Word) i) (att d (s.2.2 i).1 (p.2.2 i))
  refine Finset.measurable_prod _ fun i _ => ?_
  have he : ∀ p : State X Y n × ((s.1 → ℝ) × Marks d.rules s),
      d.index (⟨s, p.2⟩ : d.Word) i = shapeIndex d s i :=
    fun p => index_eq_shapeIndex d (⟨s, p.2⟩ : d.Word) i
  simp only [he]
  exact (measurable_fac d hd F _ (s.2.2 i).1).comp ((hrun i.val i.isLt.le).prodMk (hmark i))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- On a complete valid word which meets the request, the forward density times the test
function at the requested marks is the recursive integrand. -/
theorem forwardDensity_mul_eq_tail (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    {t : ℕ} (q : Request (J := J) t) (S : (Fin t → TaggedMark d) → ℝ≥0∞) (r : State X Y n)
    (g : d.Word) (hg : g ∈ complete d) (hreq : d.requested q g) :
    ENNReal.ofReal (d.forwardDensity F r g) * S (fun i => d.readRequest (q i) g) =
      tail d F q g.priority S r Finset.univ 0 (fun i => ⟨(q i).1, Sum.inl ()⟩) g.attempts := by
  obtain ⟨hv, hu⟩ := hg
  have hlen : g.attempts.length = g.1.2.1.val := by simp [Word.attempts]
  have hget : ∀ k (h : k < g.attempts.length),
      getElem g.attempts k h = g.attempt ⟨k, hlen ▸ h⟩ := by
    intro k h
    simp [Word.attempts]
  have hpend : ∀ k, g.pending k = (g.attempts.take k).foldl (nxt d) Finset.univ := by
    intro k
    unfold Word.pending
    rw [hu]
    congr 1
    funext A a
    obtain ⟨j, o⟩ := a
    cases o
    · rfl
    · simp [nxt]
  have hidx : ∀ k : Fin g.1.2.1.val,
      d.index g k = idx d 0 g.attempts k.val (hlen.symm ▸ k.isLt) :=
    fun k => index_eq_idx d g k.val _ k.isLt
  have huniq : ∀ (k k' : Fin g.1.2.1.val), d.index g k = d.index g k' → k = k' := by
    intro k k' h
    rw [hidx, hidx] at h
    exact Fin.ext (idx_injective d _ _ _ _ _ _ h)
  have hrec : record d q 0 (fun i => ⟨(q i).1, Sum.inl ()⟩) g.attempts =
      fun i => d.readRequest (q i) g := by
    funext i
    obtain ⟨k, hk, -⟩ := hreq i
    have hk' : k.val < g.attempts.length := hlen.symm ▸ k.isLt
    rw [record_of_eq d q 0 _ _ i k.val hk' (hk.symm.trans (hidx k)), hget]
    have hfind : (List.finRange g.1.2.1.val).find? (fun i' => d.index g i' = q i) = some k := by
      cases h : (List.finRange g.1.2.1.val).find? (fun i' => d.index g i' = q i) with
      | none =>
        have := List.find?_eq_none.mp h k (List.mem_finRange k)
        exact absurd (decide_eq_true hk) this
      | some k2 =>
        have h2 : d.index g k2 = q i := by simpa using List.find?_some h
        rw [huniq k2 k (h2.trans hk.symm)]
    unfold StepData.readRequest
    rw [hfind]
    have helim : ∀ z : Unit ⊕ (d.rules (g.1.2.2 k).1).Mark,
        z.getRight?.elim (Sum.inl ()) Sum.inr = z := by
      intro z
      cases z <;> rfl
    exact congrArg (Sigma.mk (g.1.2.2 k).1) (helim (g.2.2 k))
  rw [tail_eq, hrec, weight_eq_prod, forwardDensity_eq_prod d hd]
  · congr 1
    refine Fintype.prod_equiv (finCongr hlen.symm) _ _ fun i => ?_
    simp only [finCongr_apply, Fin.val_cast]
    rw [hidx, hget]
  · intro k h
    have hk : k < g.1.2.1.val := hlen ▸ h
    have hv' := hv.2.1 ⟨k, hk⟩
    dsimp only at hv'
    rw [hget, ← hpend]
    exact ⟨hv'.1, hv'.2.2⟩
  · have h := hv.2.2
    rwa [hpend, List.take_of_length_le hlen.le] at h
  · intro k h ⟨i, hi⟩
    obtain ⟨k', hk', hsome⟩ := hreq i
    have he : (⟨k, hlen ▸ h⟩ : Fin g.1.2.1.val) = k' :=
      huniq _ _ (((hidx ⟨k, hlen ▸ h⟩).trans hi.symm).trans hk'.symm)
    rw [hget, he]
    exact hsome
  · intro i
    obtain ⟨k, hk, -⟩ := hreq i
    have := idx_le_hits d 0 g.attempts k.val (hlen.symm ▸ k.isLt)
    rw [← hidx, hk] at this
    exact this

end SigmaModel.HistorySelectedMarks
