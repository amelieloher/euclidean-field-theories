module

public import SigmaModel.Defs.Hist.Hypotheses

/-!
# Histories commute with a change of the fields away from them (P2:L3790)
A sitewise change of the state inside a set of blocks commutes with every history
whose sites avoid that set, and leaves the local weight of the history unchanged.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.DelReverseDensity

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- A sitewise change of both fields. -/
@[expose] def sitewise (a : X → Sph n → Sph n) (c : Y → Sph n → Sph n) (r : State X Y n) :
    State X Y n :=
  (fun x => a x (r.1 x), fun y => c y (r.2 y))

/-- The change is the identity outside the blocks `P`. -/
structure Supported (d : StepData X Y (Site R R) J n) (P : Finset (Site R R))
    (a : X → Sph n → Sph n) (c : Y → Sph n → Sph n) : Prop where
  fine : ∀ x, d.block x ∉ P → ∀ s, a x s = s
  coarse : ∀ y, d.obsBlock y ∉ P → ∀ s, c y s = s

variable {d : StepData X Y (Site R R) J n} {P : Finset (Site R R)}
  {a : X → Sph n → Sph n} {c : Y → Sph n → Sph n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem agree_sitewise (h : Supported d P a c) {S : Finset (Site R R)} (hS : Disjoint S P)
    (r : State X Y n) : d.Agree S (sitewise a c r) r := by
  intro z hz
  have hz' : d.blockOf z ∉ P := Finset.disjoint_left.1 hS hz
  cases z with
  | inl x => exact h.fine x hz' _
  | inr y => exact h.coarse y hz' _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem map_sitewise (h : Supported d P a c) {j : J} (hj : (d.rules j).Local)
    (hP : Disjoint (d.rules j).patch P) (mark : (d.rules j).Mark) (r : State X Y n) :
    (d.rules j).map mark (sitewise a c r) = sitewise a c ((d.rules j).map mark r) := by
  obtain ⟨hsub, h1, h2, hloc⟩ := hj
  have hag := agree_sitewise h hP r
  obtain ⟨-, -, hf, hc⟩ := hloc (sitewise a c r) r (fun x hx => hag (Sum.inl x) hx)
    (fun y hy => hag (Sum.inr y) hy)
  refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
  · by_cases hx : d.block x ∈ (d.rules j).moving
    · rw [hf mark x hx]
      exact (h.fine x (Finset.disjoint_left.1 hP (hsub hx)) _).symm
    · rw [h1 _ mark x hx]
      change a x (r.1 x) = a x (((d.rules j).map mark r).1 x)
      rw [h1 r mark x hx]
  · by_cases hy : d.obsBlock y ∈ (d.rules j).moving
    · rw [hc mark y hy]
      exact (h.coarse y (Finset.disjoint_left.1 hP (hsub hy)) _).symm
    · rw [h2 _ mark y hy]
      change c y (r.2 y) = c y (((d.rules j).map mark r).2 y)
      rw [h2 r mark y hy]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem attemptMap_symm_sitewise (h : Supported d P a c) (t : Attempt d.rules)
    (ht : (d.rules t.1).Local) (hP : Disjoint (d.rules t.1).patch P) (r : State X Y n) :
    (attemptMap t).symm (sitewise a c r) = sitewise a c ((attemptMap t).symm r) := by
  obtain ⟨j, m⟩ := t
  cases m with
  | none => rfl
  | some mark =>
    change ((d.rules j).map mark).symm (sitewise a c r) =
      sitewise a c (((d.rules j).map mark).symm r)
    rw [Equiv.symm_apply_eq, map_sitewise h ht hP, Equiv.apply_symm_apply]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem foldl_sitewise (h : Supported d P a c) (l : List (Attempt d.rules))
    (hl : ∀ t ∈ l, (d.rules t.1).Local ∧ Disjoint (d.rules t.1).patch P) (r : State X Y n) :
    l.foldl (fun z t => (attemptMap t).symm z) (sitewise a c r) =
      sitewise a c (l.foldl (fun z t => (attemptMap t).symm z) r) := by
  induction l generalizing r with
  | nil => rfl
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, attemptMap_symm_sitewise h t ht.1 ht.2,
      ih fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_subset (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  unfold Word.pending
  refine List.foldlRecOn (g.attempts.take k) _ (motive := fun A => A ⊆ g.1.1)
    Finset.Subset.rfl fun A hA t _ => ?_
  cases t.2 with
  | none => exact (Finset.erase_subset _ _).trans hA
  | some _ => exact Finset.union_subset hA Finset.inter_subset_right

variable {g : d.Word}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem label_mem (hg : g.Valid) (i : Fin g.1.2.1.val) : (g.attempt i).1 ∈ g.1.1 :=
  pending_subset g i.val (hg.2.1 i).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem patch_disjoint (hgP : Disjoint g.sites P) {j : J} (hj : j ∈ g.1.1) :
    Disjoint (d.rules j).patch P :=
  Finset.disjoint_of_subset_left
    (Finset.subset_biUnion_of_mem (fun k => (d.rules k).patch) hj) hgP

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem attempts_good (hloc : ∀ j, (d.rules j).Local) (hg : g.Valid)
    (hgP : Disjoint g.sites P) (t : Attempt d.rules) (ht : t ∈ g.attempts) :
    (d.rules t.1).Local ∧ Disjoint (d.rules t.1).patch P := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
  exact ⟨hloc _, patch_disjoint hgP (label_mem hg i)⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undo_sitewise (h : Supported d P a c) (hloc : ∀ j, (d.rules j).Local)
    (hg : g.Valid) (hgP : Disjoint g.sites P) (r : State X Y n) :
    g.undo (sitewise a c r) = sitewise a c (g.undo r) :=
  foldl_sitewise h _ (fun t ht => attempts_good hloc hg hgP t (List.mem_reverse.1 ht)) r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem preTest_sitewise (h : Supported d P a c) (hloc : ∀ j, (d.rules j).Local)
    (hg : g.Valid) (hgP : Disjoint g.sites P) (r : State X Y n) (i : ℕ) :
    d.preTest g (sitewise a c r) i = sitewise a c (d.preTest g r i) :=
  foldl_sitewise h _ (fun t ht => attempts_good hloc hg hgP t
    (List.mem_of_mem_drop (List.mem_reverse.1 ht))) r

omit [DecidableEq X] [DecidableEq Y] in
theorem localWeight_sitewise {C : ℝ} {Q : ℕ} {c₀ cPath : ℝ}
    (hR : RuleProperties d C Q c₀ cPath) (h : Supported d P a c) {cap : ℕ}
    (hg : g.IsHistory cap) (hgP : Disjoint g.sites P) (r : State X Y n) :
    d.localWeight g (sitewise a c r) = d.localWeight g r := by
  have hv := hg.1
  have hpre := preTest_sitewise h hR.locality hv hgP r
  have hdis : ∀ i : Fin g.1.2.1.val, Disjoint (d.rules (g.attempt i).1).patch P :=
    fun i => patch_disjoint hgP (label_mem hv i)
  have hjac : d.jacobian g (sitewise a c r) = d.jacobian g r := by
    unfold StepData.jacobian
    refine Finset.prod_congr rfl fun i _ => ?_
    split
    · rfl
    rw [hpre]
    exact hR.jacLocal _ _ _ _ (agree_sitewise h (hdis i) _)
  have hden : ∀ i, d.attemptDensity g (sitewise a c r) i = d.attemptDensity g r i := by
    intro i
    have hag := agree_sitewise h (hdis i) (d.preTest g r i.val)
    obtain ⟨hp, hf, -⟩ := (hR.locality (g.attempt i).1).2.2.2 (sitewise a c (d.preTest g r i.val))
      (d.preTest g r i.val) (fun x hx => hag (Sum.inl x) hx) (fun y hy => hag (Sum.inr y) hy)
    unfold StepData.attemptDensity
    rw [hpre]
    split
    · exact hp
    · exact hf _
  have hcut : ∀ z ∈ d.cutoffsFor g,
      d.cutoff z (g.undo (sitewise a c r)) = d.cutoff z (g.undo r) := by
    intro z hz
    obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hz).2
    obtain ⟨hbz, hbm⟩ := Finset.mem_inter.1 hb
    obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.1 hbm
    have hjg : j ∈ g.1.1 := by
      rw [hg.2.2.1]
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_insert_self _ _⟩
    have hsub := hR.cutoffPatch z j ⟨b, Finset.mem_inter.2 ⟨hbz, hbj⟩⟩
    rw [undo_sitewise h hR.locality hv hgP]
    exact hR.cutoffLocal _ _ _ (agree_sitewise h
      (Finset.disjoint_of_subset_left hsub (patch_disjoint hgP hjg)) _)
  unfold StepData.localWeight
  rw [hjac, Finset.prod_congr rfl hcut]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [hden]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList (γ : d.Collection) (g : d.Word) :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  unfold memberList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, Sum.getRight?_eq_some_iff.1 hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, by simp [hj]⟩
    simp [members, hj]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem history_of_mem {γ : d.Collection} {cap : ℕ} (hγ : Collection.Valid cap γ)
    {g : d.Word} (hg : g ∈ memberList γ) : g.IsHistory cap := by
  obtain ⟨j, hj⟩ := (mem_memberList γ g).1 hg
  exact (hγ.1 j g hj).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem collection_undo_sitewise (h : Supported d P a c) (hloc : ∀ j, (d.rules j).Local)
    {γ : d.Collection} {cap : ℕ} (hγ : Collection.Valid cap γ)
    (hγP : ∀ g ∈ memberList γ, Disjoint g.sites P) (r : State X Y n) :
    Collection.undo γ (sitewise a c r) = sitewise a c (Collection.undo γ r) := by
  unfold Collection.undo
  have key : ∀ (l : List d.Word), (∀ g ∈ l, g.Valid ∧ Disjoint g.sites P) →
      ∀ r, l.foldl (fun z g => g.undo z) (sitewise a c r) =
        sitewise a c (l.foldl (fun z g => g.undo z) r) := by
    intro l
    induction l with
    | nil => intro _ r; rfl
    | cons g l ih =>
      intro hl r
      have hg := hl g List.mem_cons_self
      rw [List.foldl_cons, List.foldl_cons, undo_sitewise h hloc hg.1 hg.2,
        ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')]
  exact key _ (fun g hg => ⟨(history_of_mem hγ hg).1, hγP g hg⟩) r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A state is unchanged by the histories of a collection at the blocks which they avoid. -/
theorem collection_undo_eq (hloc : ∀ j, (d.rules j).Local) {γ : d.Collection} {cap : ℕ}
    (hγ : Collection.Valid cap γ) (z : X ⊕ Y)
    (hz : ∀ g ∈ memberList γ, d.blockOf z ∉ g.sites) (r : State X Y n) :
    joinState (Collection.undo γ r) z = joinState r z := by
  have hstep : ∀ (t : Attempt d.rules), d.blockOf z ∉ (d.rules t.1).patch → ∀ s,
      joinState ((attemptMap t).symm s) z = joinState s z := by
    rintro ⟨j, m⟩ ht s
    cases m with
    | none => rfl
    | some mark =>
      obtain ⟨hsub, h1, h2, -⟩ := hloc j
      have hm : d.blockOf z ∉ (d.rules j).moving := fun h => ht (hsub h)
      change joinState (((d.rules j).map mark).symm s) z = joinState s z
      have hs : (d.rules j).map mark (((d.rules j).map mark).symm s) = s :=
        Equiv.apply_symm_apply _ _
      conv_rhs => rw [← hs]
      cases z with
      | inl x => exact (h1 _ mark x hm).symm
      | inr y => exact (h2 _ mark y hm).symm
  have hword : ∀ g ∈ memberList γ, ∀ s : State X Y n,
      joinState (g.undo s) z = joinState s z := by
    intro g hg s
    have hv := (history_of_mem hγ hg).1
    unfold Word.undo
    refine List.foldlRecOn g.attempts.reverse _ (motive := fun w => joinState w z = joinState s z)
      rfl fun w hw t ht => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 ht)
    rw [hstep _ fun h => hz g hg (Finset.mem_biUnion.2 ⟨_, label_mem hv i, h⟩)]
    exact hw
  unfold Collection.undo
  refine List.foldlRecOn (memberList γ) _ (motive := fun w => joinState w z = joinState r z)
    rfl fun w hw g hg => ?_
  rw [hword g hg]
  exact hw

end SigmaModel.DelReverseDensity
