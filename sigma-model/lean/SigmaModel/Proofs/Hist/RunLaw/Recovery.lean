module

public import SigmaModel.Proofs.Hist.RunLaw.Mass

/-!
# The recorded collection is valid and measurable (for `HistoryRunLaw`, P2:L1781, L1835–1839)

Each component of the failing labels, restricted to its neighbourhood, is a history with at
most `cap` failures, and different components have disjoint supports.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryRunLaw

/-! ## Components of the failing labels -/

section Component

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J]
  {n : ℕ} {block : X → B} {obs : Y → B} {rules : J → MoveRule X Y B block obs n} {budget : ℕ}

theorem self_mem_neighbours (j : J) : j ∈ neighbours rules j := by
  classical
  exact Finset.mem_insert_self _ _

theorem mem_component {g : Hist.Word rules (budget := budget)} {j k : J} :
    k ∈ g.component j ↔ k ∈ g.1.failures ∧ Relation.ReflTransGen
      (fun a b => a ∈ g.1.failures ∧ b ∈ g.1.failures ∧ squareAdjacent rules a b) j k := by
  classical
  unfold Hist.Word.component
  rw [Finset.mem_filter]

theorem reach_symm {F : Finset J} {j k : J}
    (h : Relation.ReflTransGen (fun a b => a ∈ F ∧ b ∈ F ∧ squareAdjacent rules a b) j k) :
    Relation.ReflTransGen (fun a b => a ∈ F ∧ b ∈ F ∧ squareAdjacent rules a b) k j := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    refine Relation.ReflTransGen.head ⟨hab.2.1, hab.1, ?_⟩ ih
    unfold squareAdjacent
    rw [Finset.inter_comm]
    exact hab.2.2

theorem component_subset_neighbourhood (g : Hist.Word rules (budget := budget)) (j : J) :
    g.component j ⊆ Hist.neighbourhood rules (g.component j) := fun k hk =>
  Finset.mem_biUnion.mpr ⟨k, hk, self_mem_neighbours k⟩

theorem failures_inter_neighbourhood (g : Hist.Word rules (budget := budget)) (j : J) :
    g.1.failures ∩ Hist.neighbourhood rules (g.component j) = g.component j := by
  ext k
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨l, hl, hkl⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hlF, hjl⟩ := mem_component.mp hl
    refine mem_component.mpr ⟨hk, hjl.tail ⟨hlF, hk, k, ?_⟩⟩
    exact Finset.mem_inter.mpr ⟨hkl, self_mem_neighbours k⟩
  · intro hk
    exact ⟨(mem_component.mp hk).1, component_subset_neighbourhood g j hk⟩

theorem connected_component {g : Hist.Word rules (budget := budget)} {j : J}
    (hj : j ∈ g.1.failures) : Hist.connected rules (g.component j) := by
  have hjj : j ∈ g.component j := mem_component.mpr ⟨hj, .refl⟩
  have key : ∀ a, Relation.ReflTransGen
      (fun a b => a ∈ g.1.failures ∧ b ∈ g.1.failures ∧ squareAdjacent rules a b) j a →
      Relation.ReflTransGen
        (fun a b => a ∈ g.component j ∧ b ∈ g.component j ∧ squareAdjacent rules a b) j a ∧
      a ∈ g.component j := by
    intro a h
    induction h with
    | refl => exact ⟨.refl, hjj⟩
    | tail h hab ih =>
      have hb := mem_component.mpr ⟨hab.2.1, h.tail hab⟩
      exact ⟨ih.1.tail ⟨ih.2, hb, hab.2.2⟩, hb⟩
  refine ⟨⟨j, hjj⟩, fun a ha b hb => ?_⟩
  exact (reach_symm (key a (mem_component.mp ha).2).1).trans (key b (mem_component.mp hb).2).1

theorem mem_component_of_meet (g : Hist.Word rules (budget := budget)) {j k x : J}
    (hk : k ∈ g.1.failures) (hxj : x ∈ Hist.neighbourhood rules (g.component j))
    (hxk : x ∈ Hist.neighbourhood rules (g.component k)) : k ∈ g.component j := by
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hxj
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxk
  obtain ⟨haF, hja⟩ := mem_component.mp ha
  obtain ⟨hbF, hkb⟩ := mem_component.mp hb
  refine mem_component.mpr ⟨hk, (hja.tail ⟨haF, hbF, x, ?_⟩).trans (reach_symm hkb)⟩
  exact Finset.mem_inter.mpr ⟨hxa, hxb⟩

/-! ## The restriction of a run -/

omit [Fintype J] in
theorem failures_restrict (g : Hist.Word rules (budget := budget)) (A : Finset J) :
    (g.restrict A).1.failures = g.1.failures ∩ A := by
  classical
  ext k
  let positions := (List.finRange g.1.2.1.val).filter fun i => (g.attempt i).1 ∈ A
  change k ∈ (Finset.univ.filter fun i : Fin positions.length =>
      (g.1.2.2 (positions.get i)).2 = true).image (fun i => (g.1.2.2 (positions.get i)).1) ↔
    k ∈ (Finset.univ.filter fun i => (g.1.2.2 i).2 = true).image
      (fun i => (g.1.2.2 i).1) ∩ A
  have hpos : ∀ p, p ∈ positions ↔ (g.1.2.2 p).1 ∈ A := by
    intro p
    simp only [positions, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    rfl
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨_, hi.2, rfl⟩, (hpos _).mp (List.get_mem _ _)⟩
  · rintro ⟨⟨p, hp, rfl⟩, hA⟩
    obtain ⟨i, hi⟩ := List.get_of_mem ((hpos p).mpr hA)
    exact ⟨i, ⟨Finset.mem_univ _, by rw [hi]; exact hp⟩, by rw [hi]⟩

omit [Fintype J] in
theorem count_restrict_le (g : Hist.Word rules (budget := budget)) (A : Finset J) :
    (g.restrict A).1.count ≤ g.1.count := by
  classical
  let positions := (List.finRange g.1.2.1.val).filter fun i => (g.attempt i).1 ∈ A
  change (Finset.univ.filter fun i : Fin positions.length =>
      (g.1.2.2 (positions.get i)).2 = true).card ≤
    (Finset.univ.filter fun i => (g.1.2.2 i).2 = true).card
  have hnd : positions.Nodup := (List.nodup_finRange _).filter _
  refine Finset.card_le_card_of_injOn positions.get (fun i hi => ?_)
    (hnd.injective_get.injOn)
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using hi

end Component

/-! ## The number of failures -/

section Count

variable {X Y B J : Type} [DecidableEq B] [Fintype B] [Fintype J] [LinearOrder J]
  {n : ℕ} {block : X → B} {obs : Y → B} {rules : J → MoveRule X Y B block obs n} {budget : ℕ}

omit [Fintype J] [LinearOrder J] in
theorem length_filter_le_sum (hne : ∀ j, (rules j).moving.Nonempty) (w : List (Attempt rules)) :
    (w.filter fun a => a.2.isSome).length ≤
      ∑ x : B, (w.filter fun a => a.2.isSome && decide (x ∈ (rules a.1).moving)).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hc : ∀ q : Attempt rules → Bool,
        ((a :: w).filter q).length = (w.filter q).length + if q a = true then 1 else 0 := by
      intro q
      rw [List.filter_cons]
      split_ifs <;> simp
    simp only [hc, Finset.sum_add_distrib]
    refine add_le_add ih ?_
    split_ifs with ha
    · obtain ⟨x, hx⟩ := hne a.1
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
      simp [ha, hx]
    · exact Nat.zero_le _

omit [Fintype B] in
theorem count_eq_length (g : Hist.Word rules (budget := budget)) (hg : g.Valid) :
    g.1.count = (g.attempts.filter fun a => a.2.isSome).length := by
  have h : ∀ i, (g.attempt i).2.isSome = (g.1.2.2 i).2 := fun i => (hg.2.1 i).2.1
  unfold Hist.Word.attempts Hist.Shape.count
  rw [List.ofFn_eq_map, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    List.mem_finRange, Function.comp, h]

end Count

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

omit [DecidableEq X] [DecidableEq Y] in
theorem count_le_cap (h : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (g : d.Word) (hg : g.Valid) (hs : SupportedWord r g.attempts) :
    g.1.count ≤ d.cap := by
  have h1 := length_filter_le_sum (fun j => (h.moving j).1) g.attempts
  rw [← count_eq_length g hg] at h1
  have h2 : (g.1.count : ℝ) ≤ C * Fintype.card (Site R R) := by
    refine le_trans (Nat.cast_le.mpr h1) ?_
    rw [Nat.cast_sum, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun x _ => (h.runCount r hr _ hs).2 x
  exact Nat.cast_le.mp (h2.trans h.cap.1)

omit [DecidableEq X] [DecidableEq Y] in
theorem collection_valid (h : RuleProperties d C P c₀ cPath) {r : State X Y n}
    (hr : r ∈ d.inputSupport) (g : d.Word) (hg : g.Valid) (hs : SupportedWord r g.attempts)
    (hh : ∀ (j : J) (g' : d.Word), g.collection j = Sum.inr g' → g'.Valid) :
    Hist.Collection.Valid d.cap g.collection := by
  classical
  have hrep : ∀ (j : J) (g' : d.Word), g.collection j = Sum.inr g' →
      j ∈ g.1.failures ∧ (∀ k ∈ g.component j, j ≤ k) ∧
        g' = g.restrict (Hist.neighbourhood d.rules (g.component j)) := by
    intro j g' hj
    unfold Hist.Word.collection at hj
    split_ifs at hj with hc
    exact ⟨hc.1, hc.2, (Sum.inr.inj hj).symm⟩
  refine ⟨fun j g' hj => ?_, fun j k g' h' hjk hj hk => ?_⟩
  · have hv := hh j g' hj
    obtain ⟨hjF, hmin, rfl⟩ := hrep j g' hj
    have hf : (g.restrict (Hist.neighbourhood d.rules (g.component j))).1.failures =
        g.component j :=
      (failures_restrict _ _).trans (failures_inter_neighbourhood g j)
    refine ⟨⟨hv, ?_, ?_, (count_restrict_le _ _).trans (count_le_cap h hr g hg hs)⟩, ?_, ?_⟩
    · rw [hf]
      exact connected_component hjF
    · rw [hf]
      rfl
    · rw [hf]
      exact mem_component.mpr ⟨hjF, .refl⟩
    · rw [hf]
      exact hmin
  · obtain ⟨hjF, hjmin, rfl⟩ := hrep j g' hj
    obtain ⟨hkF, hkmin, rfl⟩ := hrep k h' hk
    change Disjoint (Hist.neighbourhood d.rules (g.component j))
      (Hist.neighbourhood d.rules (g.component k))
    refine Finset.disjoint_left.mpr fun x hxj hxk => hjk ?_
    exact le_antisymm (hjmin k (mem_component_of_meet g hkF hxj hxk))
      (hkmin j (mem_component_of_meet g hjF hxk hxj))

/-! ## Measurability of the final state and the collection -/

/-- The labels of a component depend on the shape of the word only. -/
noncomputable def componentOf (d : StepData X Y (Site R R) J n) (F : Finset J) (j : J) :
    Finset J := by
  classical
  exact F.filter fun k => Relation.ReflTransGen
    (fun a b => a ∈ F ∧ b ∈ F ∧ squareAdjacent d.rules a b) j k

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_restrict (s : Shape J d.budget) (A : Finset J) :
    Measurable fun x : (s.1 → ℝ) × Marks d.rules s =>
      Hist.Word.restrict (⟨s, x⟩ : d.Word) A := by
  classical
  let positions := (List.finRange s.2.1.val).filter fun i => (s.2.2 i).1 ∈ A
  have h : positions.length ≤ d.budget := by
    have h1 := List.length_filter_le (fun i => decide ((s.2.2 i).1 ∈ A))
      (List.finRange s.2.1.val)
    rw [List.length_finRange] at h1
    exact h1.trans (Nat.le_of_lt_succ s.2.1.isLt)
  let s' : Shape J d.budget :=
    (A, ⟨⟨positions.length, Nat.lt_succ_of_le h⟩, fun i => s.2.2 (positions.get i)⟩)
  let φ : (s.1 → ℝ) × Marks d.rules s → (s'.1 → ℝ) × Marks d.rules s' := fun x =>
    (fun j => Hist.Word.priority (⟨s, x⟩ : d.Word) j.1, fun i => x.2 (positions.get i))
  have hφ : Measurable φ := by
    refine (Measurable.of_eval fun j : A => measurable_priority s j.1).prodMk ?_
    exact Measurable.of_eval fun i => (measurable_pi_apply (positions.get i)).comp
      measurable_snd
  exact (MovesMixture.measurable_sigmaMk (α := fun s : Shape J d.budget =>
    (s.1 → ℝ) × Marks d.rules s) s').comp hφ

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_collection : Measurable fun g : d.Word => g.collection := by
  classical
  refine Measurable.of_eval fun j => ?_
  intro t ht
  refine MovesMixture.measurableSet_sigma_iff.mpr fun s => ?_
  have h : Measurable fun x : (s.1 → ℝ) × Marks d.rules s =>
      Hist.Word.collection (⟨s, x⟩ : d.Word) j := by
    by_cases hc : j ∈ s.failures ∧ ∀ k ∈ componentOf d s.failures j, j ≤ k
    · refine (congrArg Measurable (funext fun x => ?_)).mp
        (measurable_inr.comp (measurable_restrict (d := d) s
          (Hist.neighbourhood d.rules (componentOf d s.failures j))))
      unfold Hist.Word.collection
      exact (ite_eq_left (show j ∈ (⟨s, x⟩ : d.Word).1.failures ∧
        ∀ k ∈ Hist.Word.component (⟨s, x⟩ : d.Word) j, j ≤ k from hc)).symm
    · refine (congrArg Measurable (funext fun x => ?_)).mp
        (measurable_const (a := (Sum.inl () : Unit ⊕ d.Word)))
      unfold Hist.Word.collection
      exact (ite_eq_right (show ¬ (j ∈ (⟨s, x⟩ : d.Word).1.failures ∧
        ∀ k ∈ Hist.Word.component (⟨s, x⟩ : d.Word) j, j ≤ k) from hc)).symm
  exact h ht

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_finish (hr : ∀ j, (d.rules j).Normalized) :
    Measurable fun z : State X Y n × d.Word => z.2.finish z.1 := by
  have h1 : Measurable fun z : State X Y n × d.Word => runState z.1 z.2.attempts := by
    have h : Measurable fun q : d.Word × State X Y n => runState q.2 q.1.attempts := by
      refine MovesMixture.measurable_sigma_prod (α := fun s : Shape J d.budget =>
        (s.1 → ℝ) × Marks d.rules s) fun s => ?_
      have hq : Measurable fun q : ((s.1 → ℝ) × Marks d.rules s) × State X Y n =>
          (q.2, q.1.2) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
      exact (measurable_runState hr fun i => (s.2.2 i).1).comp hq
    exact h.comp measurable_swap
  exact h1.prodMk (measurable_collection.comp measurable_snd)

end SigmaModel.HistoryRunLaw
