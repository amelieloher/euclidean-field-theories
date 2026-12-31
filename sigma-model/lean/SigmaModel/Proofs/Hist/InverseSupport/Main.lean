module

public import SigmaModel.Proofs.Hist.InverseSupport.Histories

/-!
# `HistoryInverseSupport.Stmt` (u.hist.inverse-support, P2:L1847–1857, L1878)

Compatible histories are undone one after another. Each preserves the closed
supports of the others, and the concatenated forward word is supported. Descent
and compact preimages are read on that word; the input cutoffs are read on the
patch of the one history, if any, that moves them.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInverseSupport

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-! ### The members of a collection -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList (γ : d.Collection) (g : d.Word) :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  simp [memberList, members, List.mem_filterMap, Sum.getRight?_eq_some_iff]
  constructor
  · rintro ⟨j, _, h⟩
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨j, by rw [h]; rfl, h⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem isHistory_of_mem (γ : d.Collection) (hγ : Collection.Valid d.cap γ) (g : d.Word)
    (hg : g ∈ memberList γ) : g.IsHistory d.cap := by
  obtain ⟨j, hj⟩ := (mem_memberList γ g).1 hg
  exact (hγ.1 j g hj).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pairwise_memberList (γ : d.Collection) (hγ : Collection.Valid d.cap γ) :
    (memberList γ).Pairwise fun g h => g.compatible h := by
  unfold memberList
  refine List.Pairwise.filterMap (R := fun j k => j ≠ k) _ ?_ (Finset.sort_nodup _ _)
  intro j k hjk g hg h hh
  exact hγ.2 j k g h hjk (Sum.getRight?_eq_some_iff.1 hg) (Sum.getRight?_eq_some_iff.1 hh)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem length_memberList (γ : d.Collection) : (memberList γ).length ≤ Fintype.card J := by
  refine (List.length_filterMap_le _ _).trans ?_
  rw [Finset.length_sort]
  exact Finset.card_le_univ _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Inserting a compatible history adds it to the list of members. -/
theorem memberList_insert (γ : d.Collection) (hγ : Collection.Valid d.cap γ) (g : d.Word)
    (hg : g.IsHistory d.cap) (hc : ∀ h ∈ memberList γ, g.compatible h) :
    (memberList (Collection.insert γ g)).Perm (g :: memberList γ) := by
  classical
  have hne : g.1.failures.Nonempty := hg.2.1.1
  set j := g.1.failures.min' hne with hj
  have hjg : j ∈ g.1.failures := g.1.failures.min'_mem hne
  have hins : Collection.insert γ g = Function.update γ j (Sum.inr g) := by
    unfold Collection.insert
    rw [dite_eq_left hne]
  have hfree : γ j = Sum.inl () := by
    cases h : γ j with
    | inl u => rfl
    | inr h' =>
      have hmem : h' ∈ memberList γ := (mem_memberList γ h').2 ⟨j, h⟩
      have h1 : j ∈ g.1.1 := failures_subset g hg.1 hjg
      have h2 : j ∈ h'.1.1 :=
        failures_subset h' (isHistory_of_mem γ hγ h' hmem).1 (hγ.1 j h' h).2.1
      exact (Finset.disjoint_left.1 (hc h' hmem) h1 h2).elim
  have hjm : j ∉ members γ := by simp [members, hfree]
  have hmem : members (Collection.insert γ g) = insert j (members γ) := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [members, hins]
    · simp [members, hins, hk]
  have hsort : ((insert j (members γ)).sort).Perm (j :: (members γ).sort) := by
    refine (Finset.sort_perm_toList _ _).trans ((Finset.toList_insert hjm).trans ?_)
    exact (Finset.sort_perm_toList _ _).symm.cons j
  have hval : (Collection.insert γ g j).getRight? = some g := by
    rw [hins, Function.update_self]
    rfl
  have hrest : (members γ).sort.filterMap (fun k => (Collection.insert γ g k).getRight?) =
      memberList γ := by
    refine List.filterMap_congr fun k hk => ?_
    have hkj : k ≠ j := fun h => hjm (h ▸ (Finset.mem_sort _).1 hk)
    rw [hins, Function.update_of_ne hkj]
  unfold memberList at hrest ⊢
  rw [hmem]
  refine (hsort.filterMap _).trans ?_
  rw [List.filterMap_cons_some (f := fun k => (Collection.insert γ g k).getRight?) hval, hrest]

/-! ### Lists of compatible histories -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The order of compatible histories does not matter. -/
theorem foldl_undo_perm (hl : ∀ j, (d.rules j).Local) {L L' : List d.Word}
    (hperm : L.Perm L') (hL : ∀ g ∈ L, g.IsHistory d.cap)
    (hc : L.Pairwise fun g h => g.compatible h) (r : State X Y n) :
    L.foldl (fun z g => g.undo z) r = L'.foldl (fun z g => g.undo z) r := by
  refine hperm.foldl_eq' (fun x hx y hy z => ?_) r
  by_cases hxy : x = y
  · rw [hxy]
  · have : Std.Symm fun g h : d.Word => g.compatible h := ⟨compatible_symm⟩
    have h : x.compatible y := hc.forall hx hy hxy
    exact undo_comm hl y x (hL y hy) (hL x hx) (compatible_symm x y h) z

/-- The concatenation of the forward words leads back to the endpoint, and every
one of its tests is supported. -/
theorem supportedWord_foldl (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (L : List d.Word) (hL : ∀ g ∈ L, g.IsHistory d.cap)
    (hc : L.Pairwise fun g h => g.compatible h) (r : State X Y n)
    (hr : ∀ g ∈ L, r ∈ d.closedSupport g) :
    SupportedWord (L.foldl (fun z g => g.undo z) r) (L.reverse.flatMap fun g => g.attempts) ∧
      runState (L.foldl (fun z g => g.undo z) r) (L.reverse.flatMap fun g => g.attempts) = r := by
  induction L generalizing r with
  | nil => exact ⟨supportedWord_nil r, by simp [runState]⟩
  | cons g L ih =>
    rw [List.pairwise_cons] at hc
    have hg := hL g List.mem_cons_self
    have hL' : ∀ h ∈ L, h.IsHistory d.cap := fun h hh => hL h (List.mem_cons_of_mem g hh)
    have hr' : ∀ h ∈ L, g.undo r ∈ d.closedSupport h := fun h hh =>
      closedSupport_undo hp hs g h hg.1 (hL' h hh).1
        (moving_disjoint_sites hp.locality g h hg (hc.1 h hh)) r
        (hr h (List.mem_cons_of_mem g hh))
    obtain ⟨h1, h2⟩ := ih hL' hc.2 (g.undo r) hr'
    have hword : ((g :: L).reverse.flatMap fun g => g.attempts) =
        (L.reverse.flatMap fun g => g.attempts) ++ g.attempts := by
      simp [List.flatMap_append]
    rw [hword, List.foldl_cons]
    refine ⟨supportedWord_append _ _ _ h1 ?_, ?_⟩
    · rw [h2]
      exact supportedWord_undo hp hs g hg.1 r (hr g List.mem_cons_self)
    · rw [runState_append, h2, runState_undo]

theorem closedSupport_foldl (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (h : d.Word) (hh : h.Valid) (L : List d.Word)
    (hL : ∀ g ∈ L, g.Valid ∧ Disjoint g.moving h.sites) (r : State X Y n)
    (hr : r ∈ d.closedSupport h) :
    L.foldl (fun z g => g.undo z) r ∈ d.closedSupport h := by
  induction L generalizing r with
  | nil => exact hr
  | cons g L ih =>
    have hg := hL g List.mem_cons_self
    exact ih (fun k hk => hL k (List.mem_cons_of_mem g hk)) _
      (closedSupport_undo hp hs g h hg.1 hh hg.2 r hr)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem foldl_agree (hl : ∀ j, (d.rules j).Local) (A : Finset (Site R R)) (L : List d.Word)
    (hL : ∀ g ∈ L, g.Valid ∧ Disjoint g.moving A) (r : State X Y n) :
    d.Agree A (L.foldl (fun z g => g.undo z) r) r := by
  induction L generalizing r with
  | nil => exact fun _ _ => rfl
  | cons g L ih =>
    intro z hz
    have hg := hL g List.mem_cons_self
    rw [List.foldl_cons, ih (fun k hk => hL k (List.mem_cons_of_mem g hk)) _ z hz]
    exact undo_join_of_not_mem hl g hg.1 z (fun hm => Finset.disjoint_left.1 hg.2 hm hz) r

/-! ### The three assertions -/

theorem undo_mem_chart (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (r : State X Y n) (hr : r ∈ d.chart) (γ : d.Collection) (hγ : Collection.Valid d.cap γ)
    (hsup : ∀ g ∈ memberList γ, r ∈ d.closedSupport g) :
    Collection.undo γ r ∈ d.chart := by
  obtain ⟨h1, h2⟩ := supportedWord_foldl hp hs _ (isHistory_of_mem γ hγ)
    (pairwise_memberList γ hγ) r hsup
  exact (chart_descent hp _ _ h1 (by rw [h2]; exact hr)).1

/-- The energy drops of one more compatible history (P2:L1848–1850). -/
theorem insert_drop (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (r : State X Y n) (hr : r ∈ d.chart) (γ : d.Collection) (hγ : Collection.Valid d.cap γ)
    (hsup : ∀ g ∈ memberList γ, r ∈ d.closedSupport g) (g : d.Word)
    (hg : g.IsHistory d.cap) (hrg : r ∈ d.closedSupport g)
    (hc : ∀ h ∈ memberList γ, g.compatible h) :
    Collection.undo (Collection.insert γ g) r ∈ d.chart ∧
      c₀ * g.1.count ≤
        d.energy (Collection.undo (Collection.insert γ g) r) -
          d.energy (Collection.undo γ r) := by
  have hL := isHistory_of_mem γ hγ
  have hpw := pairwise_memberList γ hγ
  have hperm := memberList_insert γ hγ g hg hc
  have heq : Collection.undo (Collection.insert γ g) r = g.undo (Collection.undo γ r) := by
    have h1 : (memberList (Collection.insert γ g)).Perm (memberList γ ++ [g]) :=
      hperm.trans (List.perm_append_singleton g _).symm
    have hall : ∀ h ∈ memberList (Collection.insert γ g), h.IsHistory d.cap := by
      intro h hh
      rcases List.mem_cons.1 (hperm.mem_iff.1 hh) with rfl | hh'
      exacts [hg, hL h hh']
    have hpw' : (memberList (Collection.insert γ g)).Pairwise fun g h => g.compatible h :=
      (hperm.pairwise_iff fun {a b} hab => compatible_symm a b hab).2
        (List.pairwise_cons.2 ⟨hc, hpw⟩)
    unfold Collection.undo
    rw [foldl_undo_perm hp.locality h1 hall hpw', List.foldl_append]
    rfl
  have hs' : Collection.undo γ r ∈ d.closedSupport g :=
    closedSupport_foldl hp hs g hg.1 _ (fun h hh => ⟨(hL h hh).1,
      moving_disjoint_sites hp.locality h g (hL h hh) (compatible_symm g h (hc h hh))⟩) r hrg
  have hsw := supportedWord_undo hp hs g hg.1 _ hs'
  have hdrop := chart_descent hp _ _ hsw
    (by rw [runState_undo]; exact undo_mem_chart hp hs r hr γ hγ hsup)
  rw [runState_undo, count_eq g hg.1] at hdrop
  rw [heq]
  exact hdrop

/-- Supported preimages of a compact subset of the chart (P2:L1878). -/
theorem compact_preimages (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (K : Set (State X Y n)) (hK : IsCompact K) (hKc : K ⊆ d.chart) :
    ∃ K' : Set (State X Y n), IsCompact K' ∧ K' ⊆ d.chart ∧
      ∀ r ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
        (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ K' := by
  have step : ∀ A : {A : Set (State X Y n) // IsCompact A ∧ A ⊆ d.chart},
      ∃ B : {A : Set (State X Y n) // IsCompact A ∧ A ⊆ d.chart}, A.1 ⊆ B.1 ∧
        ∀ j mark t, (t, mark) ∈ (d.rules j).support → (d.rules j).map mark t ∈ A.1 →
          t ∈ B.1 := by
    intro A
    choose B hB hBc hpre using fun j => hp.compactPreimages A.1 A.2.1 A.2.2 j
    refine ⟨⟨A.1 ∪ ⋃ j, B j, A.2.1.union (isCompact_iUnion hB),
      Set.union_subset A.2.2 (Set.iUnion_subset hBc)⟩, Set.subset_union_left, ?_⟩
    intro j mark t ht htA
    exact Or.inr (Set.mem_iUnion.2 ⟨j, hpre j mark t ht htA⟩)
  choose F hmono hF using step
  set S : ℕ → Set (State X Y n) := fun m => (F^[m] ⟨K, hK, hKc⟩).1 with hS
  have hsucc : ∀ m, S (m + 1) = (F (F^[m] ⟨K, hK, hKc⟩)).1 := fun m => by
    simp only [hS, Function.iterate_succ_apply']
  have hSmono : ∀ m, S m ⊆ S (m + 1) := fun m => by
    rw [hsucc]
    exact hmono _
  have hSstep : ∀ m j mark t, (t, mark) ∈ (d.rules j).support →
      (d.rules j).map mark t ∈ S m → t ∈ S (m + 1) := fun m j mark t ht htS => by
    rw [hsucc]
    exact hF _ j mark t ht htS
  refine ⟨S (Fintype.card J * d.budget), (F^[_] _).2.1, (F^[_] _).2.2, ?_⟩
  intro r hr γ hγ hsup
  obtain ⟨h1, h2⟩ := supportedWord_foldl hp hs _ (isHistory_of_mem γ hγ)
    (pairwise_memberList γ hγ) r hsup
  have hlen : ((memberList γ).reverse.flatMap fun g => g.attempts).length ≤
      Fintype.card J * d.budget := by
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ d.budget fun x hx => ?_).trans ?_
    · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
      rw [length_attempts]
      exact Nat.le_of_lt_succ g.1.2.1.isLt
    · rw [List.length_map, List.length_reverse, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (length_memberList γ)
  have h := word_preimage S hSmono hSstep _ _ h1 0 (by rw [h2]; exact hr)
  rw [zero_add] at h
  exact monotone_nat_of_le_succ hSmono hlen h

/-- Active collections on the output domain restore an input in the support
(P2:L1853–1857). -/
theorem undo_mem_inputSupport (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (r : State X Y n) (hr : r ∈ d.output) (γ : d.Collection) (ha : d.active ∅ r γ) :
    Collection.undo γ r ∈ d.inputSupport := by
  classical
  obtain ⟨hrc, hγ, hpos⟩ := ha
  have hL := isHistory_of_mem γ hγ
  have hpw := pairwise_memberList γ hγ
  have hchart := undo_mem_chart hp hs r hrc γ hγ fun g hg => subset_closure (hpos g hg).2
  have hcut : ∀ z, 0 < d.cutoff z (Collection.undo γ r) := by
    intro z
    by_cases hz : ∃ g ∈ memberList γ, z ∈ d.cutoffsFor g
    · obtain ⟨g, hg, hzg⟩ := hz
      have hperm := List.perm_cons_erase hg
      have hpw' := (hperm.pairwise_iff fun {a b} hab => compatible_symm a b hab).1 hpw
      rw [List.pairwise_cons] at hpw'
      have hagree : d.Agree g.sites (Collection.undo γ r) (g.undo r) := by
        unfold Collection.undo
        rw [foldl_undo_perm hp.locality hperm hL hpw, List.foldl_cons]
        refine foldl_agree hp.locality _ _ (fun h hh => ?_) _
        have hhL := List.mem_of_mem_erase hh
        exact ⟨(hL h hhL).1, moving_disjoint_sites hp.locality h g (hL h hhL)
          (compatible_symm g h (hpw'.1 h hh))⟩
      have hsub := cutoffPatch_subset hp g (hL g hg).1 z hzg
      rw [hp.cutoffLocal z _ (g.undo r) fun w hw => hagree w (hsub hw)]
      exact ((localWeight_pos_iff hp g r).1 (hpos g hg).2).2 z hzg
    · have hagree : d.Agree (d.cutoffPatch z) (Collection.undo γ r) r := by
        refine foldl_agree hp.locality _ _ (fun g hg => ⟨(hL g hg).1, ?_⟩) r
        rw [Finset.disjoint_left]
        intro x hx hxz
        exact hz ⟨g, hg, Finset.mem_filter.2
          ⟨Finset.mem_univ _, x, Finset.mem_inter.2 ⟨hxz, hx⟩⟩⟩
      rw [hp.cutoffLocal z _ r hagree, hp.outputCutoffs r hr z]
      exact one_pos
  refine subset_closure ?_
  change 0 < d.inWeight (Collection.undo γ r)
  unfold StepData.inWeight
  rw [ite_eq_left hchart]
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun z _ => hcut z)

end SigmaModel.HistoryInverseSupport

namespace SigmaModel

/-- u.hist.inverse-support, P2:L1847–1857, L1878. -/
theorem HistoryInverseSupport.proof : HistoryInverseSupport.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hp hs
  refine ⟨fun r hr γ hγ hsup => ?_, fun K hK hKc => ?_, fun r hr γ ha => ?_⟩
  · exact ⟨HistoryInverseSupport.undo_mem_chart hp hs r hr γ hγ hsup, fun g hg hrg hc =>
      HistoryInverseSupport.insert_drop hp hs r hr γ hγ hsup g hg hrg hc⟩
  · exact HistoryInverseSupport.compact_preimages hp hs K hK hKc
  · exact HistoryInverseSupport.undo_mem_inputSupport hp hs r hr γ ha

end SigmaModel
