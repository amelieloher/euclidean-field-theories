module

public import SigmaModel.Proofs.Hist.Balance.Words
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Collections of histories (for u.hist.balance, P2:L1982–1996, L2054–2058)

Slot-by-slot forms of the undone state and of the activity of a collection, the
measurability of weights and rates, and the insertion identity of the weight.
-/

public section

-- One variable block serves the whole file; several lemmas do not use every instance.
set_option linter.unusedSectionVars false

open MeasureTheory

namespace SigmaModel.HistBalance

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The pending labels touched by the content of a slot. -/
def slotSupport (x : Unit ⊕ d.Word) : Finset J :=
  Sum.elim (fun _ => ∅) (fun g => g.1.1) x

/-- The local weight of the content of a slot. -/
noncomputable def slotFactor (r : State X Y n) (x : Unit ⊕ d.Word) : ℝ :=
  Sum.elim (fun _ => 1) (fun g => d.localWeight g r) x

/-- The inverse word of the content of a slot. -/
def slotUndo (x : Unit ⊕ d.Word) (z : State X Y n) : State X Y n :=
  Sum.elim (fun _ => z) (fun g => g.undo z) x

theorem mem_memberList {γ : d.Collection} {h : d.Word} :
    h ∈ memberList γ ↔ ∃ j, γ j = Sum.inr h := by
  simp only [memberList, List.mem_filterMap, Finset.mem_sort, members, Finset.mem_filter,
    Finset.mem_univ, true_and, Sum.getRight?_eq_some_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [hj]; rfl, hj⟩

theorem forall_memberList {γ : d.Collection} {p : d.Word → Prop} :
    (∀ h ∈ memberList γ, p h) ↔ ∀ j h, γ j = Sum.inr h → p h := by
  simp only [mem_memberList]
  exact ⟨fun H j h e => H h ⟨j, e⟩, fun H h ⟨j, e⟩ => H j h e⟩

private theorem memberList_eq (γ : d.Collection) :
    memberList γ = (Finset.univ.sort : List J).filterMap fun j => (γ j).getRight? := by
  have h : (members γ).sort = (Finset.univ.sort : List J).filter fun j => (γ j).isRight := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (Finset.sortedLT_sort _).pairwise
      ((Finset.sortedLT_sort _).pairwise.filter _) fun j => ?_
    simp [members]
  rw [memberList, h, List.filterMap_filter]
  refine congrFun (congrArg List.filterMap (funext fun j => ?_)) _
  cases γ j <;> rfl

theorem undo_eq_slots (γ : d.Collection) (r : State X Y n) :
    Collection.undo γ r =
      (Finset.univ.sort : List J).foldl (fun z j => slotUndo (γ j) z) r := by
  rw [Collection.undo, memberList_eq, List.foldl_filterMap]
  refine congrFun (congrFun (congrArg List.foldl (funext fun z => funext fun j => ?_)) _) _
  cases γ j <;> rfl

theorem prod_memberList (γ : d.Collection) (r : State X Y n) :
    ((memberList γ).map fun g => d.localWeight g r).prod = ∏ j, slotFactor r (γ j) := by
  have key : ∀ l : List J,
      ((l.filterMap fun j => (γ j).getRight?).map fun g => d.localWeight g r).prod =
        (l.map fun j => slotFactor r (γ j)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rcases hj : γ j with u | g
      · rw [List.filterMap_cons_none (by rw [hj]; rfl), ih, List.map_cons, List.prod_cons, hj]
        exact (one_mul _).symm
      · rw [List.filterMap_cons_some (b := g) (by rw [hj]; rfl), List.map_cons, List.prod_cons,
          ih, List.map_cons, List.prod_cons, hj]
        rfl
  rw [memberList_eq, key, ← Finset.prod_map_toList]
  exact ((List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
    (Finset.nodup_toList _) (by simp)).map _).prod_eq

theorem measurableSet_slotSupport (A : Finset J) :
    MeasurableSet {x : Unit ⊕ d.Word | slotSupport x = A} :=
  measurableSet_sum_iff.2 ⟨.const (∅ = A), measurableSet_shape d fun s => s.1 = A⟩

theorem measurable_slotFactor (hd : Regular d) (r : State X Y n) :
    Measurable (slotFactor (d := d) r) :=
  measurable_const.sumElim (measurable_localWeight hd r)

theorem measurable_slotUndo (hd : Regular d) :
    Measurable fun p : (Unit ⊕ d.Word) × State X Y n => slotUndo p.1 p.2 :=
  measurable_sum_prod measurable_snd (measurable_wordUndo hd)

theorem measurable_undo (hd : Regular d) (r : State X Y n) :
    Measurable fun γ : d.Collection => Collection.undo γ r := by
  simp only [undo_eq_slots]
  refine measurable_foldl (fun j (γ : d.Collection) z => slotUndo (γ j) z) (fun j => ?_) _
    (f := fun _ => r) measurable_const
  have hm : Measurable fun p : d.Collection × State X Y n => (p.1 j, p.2) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  have := (measurable_slotUndo hd).comp hm
  exact this

theorem measurable_exponent (hd : Regular d) (r : State X Y n) :
    Measurable fun γ : d.Collection => d.exponent r γ :=
  ((hd.energy.comp (measurable_undo hd r)).sub_const _).const_mul _

theorem measurableSet_collectionValid (cap : ℕ) :
    MeasurableSet {γ : d.Collection | Collection.Valid cap γ} := by
  have hslot : ∀ j : J, MeasurableSet {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g →
      g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := by
    intro j
    refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · have e : Sum.inl ⁻¹' {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g →
          g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} = Set.univ :=
        Set.eq_univ_of_forall fun _ _ h => nomatch h
      rw [e]
      exact .univ
    · have e : Sum.inr ⁻¹' {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g →
          g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} =
          {g : d.Word | g.IsHistory cap} ∩
            {g | j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k} := by
        ext g
        exact ⟨fun h => h g rfl, fun h g' e => Sum.inr_injective e ▸ h⟩
      rw [e]
      exact (measurableSet_isHistory cap).inter
        (measurableSet_shape d fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k)
  have hpair : ∀ j k : J, MeasurableSet {γ : d.Collection |
      Disjoint (slotSupport (γ j)) (slotSupport (γ k))} := by
    intro j k
    have e : {γ : d.Collection | Disjoint (slotSupport (γ j)) (slotSupport (γ k))} =
        ⋃ A : Finset J, ⋃ B : Finset J, ⋃ (_ : Disjoint A B),
          {γ | slotSupport (γ j) = A} ∩ {γ | slotSupport (γ k) = B} := by
      ext γ
      simp
    rw [e]
    exact .iUnion fun A => .iUnion fun B => .iUnion fun _ =>
      ((measurableSet_slotSupport A).preimage (measurable_pi_apply j)).inter
        ((measurableSet_slotSupport B).preimage (measurable_pi_apply k))
  have e : {γ : d.Collection | Collection.Valid cap γ} =
      (⋂ j, (fun γ : d.Collection => γ j) ⁻¹' {x | ∀ g, x = Sum.inr g →
        g.IsHistory cap ∧ j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k}) ∩
      ⋂ j, ⋂ k, ⋂ (_ : j ≠ k), {γ | Disjoint (slotSupport (γ j)) (slotSupport (γ k))} := by
    ext γ
    simp only [Collection.Valid, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage]
    refine and_congr_right fun _ => ⟨fun h j k hjk => ?_, fun h j k g g' hjk hg hg' => ?_⟩
    · rcases hj : γ j with u | g
      · exact Finset.disjoint_empty_left _
      rcases hk : γ k with u | g'
      · exact Finset.disjoint_empty_right _
      exact h j k g g' hjk hj hk
    · have := h j k hjk
      rw [hg, hg'] at this
      exact this
  rw [e]
  exact .inter (.iInter fun j => measurable_pi_apply j (hslot j))
    (.iInter fun j => .iInter fun k => .iInter fun _ => hpair j k)

theorem measurableSet_active (hd : Regular d) {E : Set d.Word} (hE : MeasurableSet E)
    (r : State X Y n) : MeasurableSet {γ : d.Collection | d.active E r γ} := by
  have hslot : MeasurableSet {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g →
      g ∉ E ∧ 0 < d.localWeight g r} := by
    refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · have e : Sum.inl ⁻¹' {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g →
          g ∉ E ∧ 0 < d.localWeight g r} = Set.univ :=
        Set.eq_univ_of_forall fun _ _ h => nomatch h
      rw [e]
      exact .univ
    · have e : Sum.inr ⁻¹' {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g →
          g ∉ E ∧ 0 < d.localWeight g r} = Eᶜ ∩ {g | 0 < d.localWeight g r} := by
        ext g
        exact ⟨fun h => h g rfl, fun h g' e => Sum.inr_injective e ▸ h⟩
      rw [e]
      exact hE.compl.inter
        (measurableSet_lt measurable_const (measurable_localWeight hd r))
  have e : {γ : d.Collection | d.active E r γ} =
      {_γ | r ∈ d.chart} ∩ ({γ | Collection.Valid d.cap γ} ∩
        ⋂ j, (fun γ : d.Collection => γ j) ⁻¹' {x | ∀ g, x = Sum.inr g →
          g ∉ E ∧ 0 < d.localWeight g r}) := by
    ext γ
    simp only [StepData.active, forall_memberList, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage]
  rw [e]
  exact (MeasurableSet.const _).inter ((measurableSet_collectionValid _).inter
    (.iInter fun j => measurable_pi_apply j hslot))

theorem measurable_weight (hd : Regular d) {E : Set d.Word} (hE : MeasurableSet E)
    (r : State X Y n) : Measurable fun γ : d.Collection => d.weight E r γ := by
  classical
  unfold StepData.weight
  refine Measurable.ite (measurableSet_active hd hE r) ?_ measurable_const
  refine (measurable_exponent hd r).exp.mul ?_
  simp only [prod_memberList]
  exact Finset.measurable_prod _ fun j _ =>
    (measurable_slotFactor hd r).comp (measurable_pi_apply j)

theorem weight_nonneg (E : Set d.Word) (r : State X Y n) (γ : d.Collection) :
    0 ≤ d.weight E r γ := by
  classical
  unfold StepData.weight
  split_ifs with h
  · refine mul_nonneg (Real.exp_nonneg _) (List.prod_nonneg fun a ha => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
    exact (h.2.2 g hg).2.le
  · exact le_rfl

theorem rate_nonneg (E : Set d.Word) (r : State X Y n) (γ : d.Collection) (g : d.Word) :
    0 ≤ d.rate E r γ g := by
  classical
  unfold StepData.rate
  split_ifs with h
  · exact mul_nonneg h.2.2.2.1.le (Real.exp_nonneg _)
  · exact le_rfl

/-- A history has a nonzero rate exactly under the conditions of P2:L1982–1986. -/
theorem rate_ne_zero_iff {E : Set d.Word} {r : State X Y n} {γ : d.Collection} {g : d.Word} :
    d.rate E r γ g ≠ 0 ↔ d.active E r γ ∧ g.IsHistory d.cap ∧ g ∉ E ∧
      0 < d.localWeight g r ∧ ∀ h ∈ memberList γ, g.compatible h := by
  classical
  unfold StepData.rate
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => mul_ne_zero h.2.2.2.1.ne' (Real.exp_ne_zero _)⟩
  · exact ⟨fun H => absurd rfl H, fun H => absurd H h⟩

theorem rate_eq_of_ne_zero {E : Set d.Word} {r : State X Y n} {γ : d.Collection} {g : d.Word}
    (h : d.rate E r γ g ≠ 0) : d.rate E r γ g = d.localWeight g r *
      Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) := by
  classical
  unfold StepData.rate at h ⊢
  split_ifs at h ⊢
  · rfl
  · exact absurd rfl h

theorem measurable_insert :
    Measurable fun p : d.Collection × d.Word => Collection.insert p.1 p.2 := by
  classical
  refine measurable_prod_sigma fun s => ?_
  unfold Collection.insert
  by_cases h : s.failures.Nonempty
  · have e : (fun p : d.Collection × ((s.1 → ℝ) × Marks d.rules s) =>
        if h' : (Shape.failures s).Nonempty then
          Function.update p.1 ((Shape.failures s).min' h') (Sum.inr ⟨s, p.2⟩) else p.1) =
        fun p => Function.update p.1 (s.failures.min' h) (Sum.inr ⟨s, p.2⟩) := by
      funext p
      exact dite_eq_left h
    refine e ▸ ?_
    have hm : Measurable fun p : d.Collection × ((s.1 → ℝ) × Marks d.rules s) =>
        (p.1, (Sum.inr ⟨s, p.2⟩ : Unit ⊕ d.Word)) :=
      measurable_fst.prodMk (measurable_inr.comp
        ((measurableEmbedding_sigmaMk s).measurable.comp measurable_snd))
    have := (measurable_update' (a := s.failures.min' h)).comp hm
    exact this
  · have e : (fun p : d.Collection × ((s.1 → ℝ) × Marks d.rules s) =>
        if h' : (Shape.failures s).Nonempty then
          Function.update p.1 ((Shape.failures s).min' h') (Sum.inr ⟨s, p.2⟩) else p.1) =
        fun p => p.1 := by
      funext p
      exact dite_eq_right h
    exact e ▸ measurable_fst

theorem measurableSet_addition (hd : Regular d) {E : Set d.Word} (hE : MeasurableSet E)
    (r : State X Y n) :
    MeasurableSet {p : d.Collection × d.Word | d.active E r p.1 ∧ p.2.IsHistory d.cap ∧
      p.2 ∉ E ∧ 0 < d.localWeight p.2 r ∧ ∀ h ∈ memberList p.1, p.2.compatible h} := by
  have hcompat : ∀ j : J, MeasurableSet {p : d.Collection × d.Word |
      Disjoint p.2.1.1 (slotSupport (p.1 j))} := by
    intro j
    have e : {p : d.Collection × d.Word | Disjoint p.2.1.1 (slotSupport (p.1 j))} =
        ⋃ A : Finset J, ⋃ B : Finset J, ⋃ (_ : Disjoint A B),
          {p | p.2.1.1 = A} ∩ {p | slotSupport (p.1 j) = B} := by
      ext p
      simp
    rw [e]
    exact .iUnion fun A => .iUnion fun B => .iUnion fun _ =>
      ((measurableSet_shape d fun s => s.1 = A).preimage measurable_snd).inter
        ((measurableSet_slotSupport B).preimage
          ((measurable_pi_apply j).comp measurable_fst))
  have e : {p : d.Collection × d.Word | d.active E r p.1 ∧ p.2.IsHistory d.cap ∧
      p.2 ∉ E ∧ 0 < d.localWeight p.2 r ∧ ∀ h ∈ memberList p.1, p.2.compatible h} =
      Prod.fst ⁻¹' {γ | d.active E r γ} ∩ (Prod.snd ⁻¹' {g | g.IsHistory d.cap} ∩
        (Prod.snd ⁻¹' Eᶜ ∩ (Prod.snd ⁻¹' {g | 0 < d.localWeight g r} ∩
          ⋂ j, {p | Disjoint p.2.1.1 (slotSupport (p.1 j))}))) := by
    ext ⟨γ, g⟩
    have hc : (∀ h ∈ memberList γ, g.compatible h) ↔
        ∀ j, Disjoint g.1.1 (slotSupport (γ j)) := by
      rw [forall_memberList]
      refine forall_congr' fun j => ?_
      rcases γ j with u | h
      · exact ⟨fun _ => Finset.disjoint_empty_right _, fun _ h e => nomatch e⟩
      · exact ⟨fun H => H h rfl, fun H h' e => Sum.inr_injective e ▸ H⟩
    simp only [hc, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_iInter]
  rw [e]
  exact (measurable_fst (measurableSet_active hd hE r)).inter
    ((measurable_snd (measurableSet_isHistory _)).inter ((measurable_snd hE.compl).inter
      ((measurable_snd (measurableSet_lt measurable_const (measurable_localWeight hd r))).inter
        (.iInter hcompat))))

theorem measurable_rate (hd : Regular d) {E : Set d.Word} (hE : MeasurableSet E)
    (r : State X Y n) :
    Measurable fun p : d.Collection × d.Word => d.rate E r p.1 p.2 := by
  classical
  unfold StepData.rate
  refine Measurable.ite (measurableSet_addition hd hE r) ?_ measurable_const
  exact ((measurable_localWeight hd r).comp measurable_snd).mul
    (((measurable_exponent hd r).comp measurable_insert).sub
      ((measurable_exponent hd r).comp measurable_fst)).exp

/-! ### Insertion of one history -/

/-- `j` is the least failing label of the history `g`, the slot it occupies. -/
@[expose] def LeastFail (j : J) (g : d.Word) : Prop :=
  j ∈ g.1.failures ∧ ∀ k ∈ g.1.failures, j ≤ k

theorem insert_of_leastFail {γ : d.Collection} {g : d.Word} {j : J} (h : LeastFail j g) :
    Collection.insert γ g = Function.update γ j (Sum.inr g) := by
  classical
  have hne : g.1.failures.Nonempty := ⟨j, h.1⟩
  have hmin : g.1.failures.min' hne = j :=
    le_antisymm (Finset.min'_le _ _ h.1) (Finset.le_min' _ _ _ h.2)
  unfold Collection.insert
  rw [dite_eq_left hne, hmin]

theorem exists_leastFail {cap : ℕ} {g : d.Word} (h : g.IsHistory cap) :
    ∃ j, LeastFail j g :=
  ⟨g.1.failures.min' h.2.1.1, Finset.min'_mem _ _, fun _ hk => Finset.min'_le _ _ hk⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_support_of_fail {cap : ℕ} {g : d.Word} {j : J} (h : g.IsHistory cap)
    (hj : j ∈ g.1.failures) : j ∈ g.1.1 := by
  rw [h.2.2.1]
  refine Finset.mem_biUnion.2 ⟨j, hj, ?_⟩
  simp [neighbours]

/-- A history cannot be added where its own slot is occupied by a valid member. -/
theorem slot_empty_of_rate_ne_zero {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    {g : d.Word} {j : J} (hj : LeastFail j g) (hne : d.rate E r γ g ≠ 0) :
    γ j = Sum.inl () := by
  have h := rate_ne_zero_iff.1 hne
  rcases hk : γ j with u | k
  · rfl
  have hv := h.1.2.1.1 j k hk
  have hc := h.2.2.2.2 k (mem_memberList.2 ⟨j, hk⟩)
  exact absurd (mem_support_of_fail hv.1 hv.2.1)
    (Finset.disjoint_left.1 hc (mem_support_of_fail h.2.1 hj.1))

theorem valid_insert_iff {cap : ℕ} {γ : d.Collection} {g : d.Word} {j : J}
    (hγ : γ j = Sum.inl ()) (hg : g.IsHistory cap) (hj : LeastFail j g) :
    Collection.Valid cap (Function.update γ j (Sum.inr g)) ↔
      Collection.Valid cap γ ∧ ∀ h ∈ memberList γ, g.compatible h := by
  have hne : ∀ {k h}, γ k = Sum.inr h → k ≠ j := by
    intro k h hk e
    rw [e, hγ] at hk
    exact nomatch hk
  have hself : Function.update γ j (Sum.inr g) j = Sum.inr g := Function.update_self ..
  have hold : ∀ {k h}, γ k = Sum.inr h → Function.update γ j (Sum.inr g) k = Sum.inr h := by
    intro k h hk
    rw [Function.update_of_ne (hne hk), hk]
  constructor
  · intro H
    refine ⟨⟨fun k h hk => H.1 k h (hold hk),
      fun k l a b hkl hk hl => H.2 k l a b hkl (hold hk) (hold hl)⟩, ?_⟩
    rw [forall_memberList]
    exact fun k h hk => H.2 j k g h (hne hk).symm hself (hold hk)
  · rintro ⟨H, hc⟩
    rw [forall_memberList] at hc
    have hcase : ∀ k h, Function.update γ j (Sum.inr g) k = Sum.inr h →
        (k = j ∧ h = g) ∨ (k ≠ j ∧ γ k = Sum.inr h) := by
      intro k h hk
      by_cases e : k = j
      · rw [e, hself] at hk
        exact Or.inl ⟨e, (Sum.inr_injective hk).symm⟩
      · rw [Function.update_of_ne e] at hk
        exact Or.inr ⟨e, hk⟩
    refine ⟨fun k h hk => ?_, fun k l a b hkl hk hl => ?_⟩
    · rcases hcase k h hk with ⟨rfl, rfl⟩ | ⟨_, hk'⟩
      · exact ⟨hg, hj.1, hj.2⟩
      · exact H.1 k h hk'
    · rcases hcase k a hk with ⟨rfl, rfl⟩ | ⟨_, hk'⟩
      · rcases hcase l b hl with ⟨rfl, _⟩ | ⟨_, hl'⟩
        · exact absurd rfl hkl
        · exact hc l b hl'
      · rcases hcase l b hl with ⟨rfl, rfl⟩ | ⟨_, hl'⟩
        · exact (show Disjoint b.1.1 a.1.1 from hc k a hk').symm
        · exact H.2 k l a b hkl hk' hl'

theorem forall_memberList_update {γ : d.Collection} {g : d.Word} {j : J}
    (hγ : γ j = Sum.inl ()) {p : d.Word → Prop} :
    (∀ h ∈ memberList (Function.update γ j (Sum.inr g)), p h) ↔
      p g ∧ ∀ h ∈ memberList γ, p h := by
  simp only [forall_memberList]
  constructor
  · intro H
    refine ⟨H j g (Function.update_self ..), fun k h hk => H k h ?_⟩
    have e : k ≠ j := by
      intro e
      rw [e, hγ] at hk
      exact nomatch hk
    rw [Function.update_of_ne e, hk]
  · rintro ⟨hg, H⟩ k h hk
    by_cases e : k = j
    · rw [e, Function.update_self] at hk
      exact Sum.inr_injective hk ▸ hg
    · rw [Function.update_of_ne e] at hk
      exact H k h hk

theorem active_insert_iff {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    {g : d.Word} {j : J} (hγ : γ j = Sum.inl ()) (hg : g.IsHistory d.cap)
    (hj : LeastFail j g) :
    d.active E r (Function.update γ j (Sum.inr g)) ↔ d.rate E r γ g ≠ 0 := by
  rw [rate_ne_zero_iff]
  unfold StepData.active
  rw [valid_insert_iff hγ hg hj, forall_memberList_update hγ]
  constructor
  · rintro ⟨hr, ⟨hv, hc⟩, hgE, H⟩
    exact ⟨⟨hr, hv, H⟩, hg, hgE.1, hgE.2, hc⟩
  · rintro ⟨⟨hr, hv, H⟩, _, hgE, hga, hc⟩
    exact ⟨hr, ⟨hv, hc⟩, ⟨hgE, hga⟩, H⟩

/-- The weight of a collection with one more history is the old weight times the rate. -/
theorem weight_insert {E : Set d.Word} {r : State X Y n} {γ : d.Collection} {g : d.Word}
    {j : J} (hγ : γ j = Sum.inl ()) (hg : g.IsHistory d.cap) (hj : LeastFail j g) :
    d.weight E r (Function.update γ j (Sum.inr g)) = d.weight E r γ * d.rate E r γ g := by
  classical
  have hiff := active_insert_iff (E := E) (r := r) hγ hg hj
  by_cases h : d.rate E r γ g ≠ 0
  · rw [rate_eq_of_ne_zero h, insert_of_leastFail hj]
    unfold StepData.weight
    rw [ite_eq_left (hiff.2 h), ite_eq_left (rate_ne_zero_iff.1 h).1, prod_memberList,
      prod_memberList]
    have hprod : ∏ k, slotFactor r (Function.update γ j (Sum.inr g) k) =
        d.localWeight g r * ∏ k, slotFactor r (γ k) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun k => slotFactor r (γ k)) (Finset.mem_univ j),
        Function.update_self, hγ]
      have hrest : ∏ k ∈ Finset.univ.erase j, slotFactor r (Function.update γ j (Sum.inr g) k)
          = ∏ k ∈ Finset.univ.erase j, slotFactor r (γ k) :=
        Finset.prod_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]
      exact congrArg (d.localWeight g r * ·) (one_mul _).symm
    rw [hprod, Real.exp_sub]
    field_simp
  · rw [not_ne_iff.1 h, mul_zero]
    unfold StepData.weight
    exact ite_eq_right fun ha => h (hiff.1 ha)

end SigmaModel.HistBalance
