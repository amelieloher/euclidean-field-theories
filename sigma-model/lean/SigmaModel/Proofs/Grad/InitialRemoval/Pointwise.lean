module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Defs.Hist.Prefix
public import SigmaModel.Proofs.Hist.Interleaving.Main
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Commute

/-!
# `GradInitialRemoval`, the change at one omitted history (l.grad.initial, Step 2)

Target: P2:L3606–3650. Omitting a history applies just its forward moves to the input
(P2:L3624, L3709). These moves are taken one at a time in the order of a good prefix order,
and the weighted Cauchy–Schwarz inequality of P2:L3640–3643 bounds the squared change by the
squared increments with weights `2^t`. The weight of the history at a site is at most the
weight of every label whose increment occurs (P2:L3644).

Everything here is deterministic: one complete valid word over an input state.
-/

@[expose] public section

namespace SigmaModel.GradInitialRemoval

open Compact Hist Grad HistoryInterleaving HistoryPrefixEndpoints

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (h : StepData X Y (Site R R) J n)

/-- The word of the history whose slot is `m`. -/
noncomputable abbrev componentWord (g : h.Word) (m : J) : h.Word :=
  g.restrict (neighbourhood h.rules (g.component m))

/-! ### Omitting one history -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem collection_eq {g : h.Word} {m : J} (hm : m ∈ members g.collection) :
    g.collection m = Sum.inr (componentWord h g m) := by
  classical
  have hc := (mem_members_collection g m).mp hm
  simp only [Word.collection, ite_eq_left hc]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem members_erase (γ : h.Collection) (m : J) :
    members (Collection.erase γ m) = (members γ).erase m := by
  ext k
  have h1 (δ : h.Collection) : k ∈ members δ ↔ (δ k).isRight = true := by simp [members]
  rw [Finset.mem_erase, h1, h1]
  by_cases hk : k = m
  · subst hk
    simp [Collection.erase]
  · simp [Collection.erase, hk]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem memberList_erase (g : h.Word) (m : J) :
    memberList (Collection.erase g.collection m) =
      ((members g.collection).erase m).sort.map (componentWord h g) := by
  rw [memberList, members_erase, ← List.filterMap_eq_map]
  refine List.filterMap_congr fun k hk => ?_
  obtain ⟨hne, hk⟩ := Finset.mem_erase.mp ((Finset.mem_sort _).mp hk)
  rw [Collection.erase, Function.update_of_ne hne, collection_eq h hk]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The state after a complete run, with the component of one slot applied first. -/
private theorem runState_component_first (hloc : ∀ j, (h.rules j).Local) {g : h.Word}
    (hg : g.Valid) {m : J} (hm : m ∈ members g.collection) (r : State X Y n) :
    runState r g.attempts = runState r
      ((m :: ((members g.collection).erase m).sort.reverse).flatMap
        fun k => (componentWord h g k).attempts) := by
  classical
  set ks := m :: ((members g.collection).erase m).sort.reverse with hks
  have hnd : ks.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_reverse.mpr (Finset.sort_nodup _ _)⟩
    simp
  have hks_mem : ∀ k ∈ ks, k ∈ members g.collection := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hm
    · exact Finset.mem_of_mem_erase ((Finset.mem_sort _).mp (List.mem_reverse.mp hk))
  rw [← runState_filter_isSome g.attempts, ← runState_filter_isSome (List.flatMap _ _),
    List.filter_flatMap]
  have hmem : ∀ a ∈ g.attempts.filter (fun a => a.2.isSome),
      a.2.isSome = true ∧ a.1 ∈ g.1.failures := fun a ha => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    exact ⟨h2, mem_failures_of_isSome hg h1 h2⟩
  have hroot : ∀ a ∈ g.attempts.filter (fun a => a.2.isSome), root g a.1 ∈ ks := by
    intro a ha
    have h1 := root_mem_members (hmem a ha).2
    by_cases he : root g a.1 = m
    · rw [he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr ((Finset.mem_sort _).mpr
        (Finset.mem_erase.mpr ⟨he, h1⟩)))
  have hcl := foldl_flatMap_classes (fun z (a : Attempt h.rules) => attemptMap a z)
    (fun a => root g a.1) ks (g.attempts.filter fun a => a.2.isSome) r hnd hroot
    (fun a ha b hb hne z => attemptMap_comm hloc (hmem a ha).1 (hmem b hb).1 (hmem a ha).2
      (hmem b hb).2 hne z)
  refine hcl.trans (congrArg (runState r) (List.flatMap_congr fun k hk => ?_))
  have hk' := hks_mem k hk
  rw [attempts_restrict, List.filter_filter, List.filter_filter]
  refine List.filter_congr fun a ha => ?_
  cases hs : a.2.isSome
  · simp
  · have haf := mem_failures_of_isSome hg ha hs
    simp [mem_neighbourhood_component haf, mem_component_iff_root haf hk']

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Omitting the history at slot `m` applies its forward moves to the input (P2:L3624). -/
theorem undo_erase_collection (hloc : ∀ j, (h.rules j).Local) {g : h.Word} (hg : g.Valid)
    {m : J} (hm : m ∈ members g.collection) (r : State X Y n) :
    Collection.undo (Collection.erase g.collection m) (runState r g.attempts) =
      runState r (componentWord h g m).attempts := by
  set L := ((members g.collection).erase m).sort with hL
  have hrun : runState r g.attempts =
      runState (runState r (componentWord h g m).attempts)
        ((L.map (componentWord h g)).reverse.flatMap Word.attempts) := by
    rw [runState_component_first h hloc hg hm r, ← List.map_reverse, List.flatMap_map]
    simp only [List.flatMap_cons, runState, List.foldl_append, hL]
  rw [Collection.undo, memberList_erase, ← hL, hrun]
  exact foldl_undo_runState _ _

/-! ### The prefix order -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The failures of a history, taken in a good order, end where its word ends. -/
theorem runState_order (hloc : ∀ j, (h.rules j).Local) {o : PrefixOrder h}
    (hgood : PrefixOrder.Good h o) {g : h.Word} (hg : g.Valid) (hu : g.1.1 = Finset.univ)
    {m : J} (hm : m ∈ g.1.failures) (r : State X Y n) :
    runState r ((o g m).map g.attempt) = runState r (componentWord h g m).attempts := by
  classical
  obtain ⟨hnd, hmemo, -, hdag, -⟩ := hgood g hg hu m
  have hsel : ClosedSelection g.attempt (o g m) :=
    ⟨hnd, fun i hi => ((hmemo i).1 hi).1, fun i k hk hi hik hadj => hdag i k hk hi hik hadj⟩
  set sel := (List.finRange g.1.2.1.val).filter
    fun i => (g.attempt i).2.isSome && decide ((g.attempt i).1 ∈ g.component m) with hsel_def
  have hmem : ∀ i, i ∈ sel ↔ i ∈ o g m := by
    intro i
    simp [hsel_def, hmemo i, hm]
  have hpw : sel.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have hsel' : ClosedSelection g.attempt sel := by
    refine hsel.reorder ((List.nodup_finRange _).filter _) hmem fun i k hi hk hik _ => ?_
    have hi' := List.idxOf_lt_length_iff.mpr ((hmem i).mpr hi)
    have hk' := List.idxOf_lt_length_iff.mpr ((hmem k).mpr hk)
    rcases lt_trichotomy (sel.idxOf i) (sel.idxOf k) with hlt | heq | hgt
    · exact hlt
    · have : i = k := by
        rw [← List.getElem_idxOf hi', ← List.getElem_idxOf hk']
        simp only [heq]
      exact absurd this hik.ne
    · have := List.pairwise_iff_getElem.mp hpw _ _ hk' hi' hgt
      rw [List.getElem_idxOf, List.getElem_idxOf] at this
      exact absurd (this.trans hik) (lt_irrefl _)
  rw [← runState_selected_eq hloc hsel hsel' hmem r,
    ← runState_filter_isSome (componentWord h g m).attempts, attempts_restrict]
  have hatt : g.attempts = (List.finRange g.1.2.1.val).map g.attempt := List.ofFn_eq_map
  rw [hatt, List.filter_map, List.filter_map, List.filter_filter, hsel_def]
  refine congrArg (fun l => runState r (l.map g.attempt)) (List.filter_congr fun i _ => ?_)
  simp only [Function.comp_apply]
  cases hs : (g.attempt i).2.isSome
  · simp
  · have haf : (g.attempt i).1 ∈ g.1.failures :=
      mem_failures_of_isSome hg (List.mem_ofFn.mpr ⟨i, rfl⟩) hs
    simp [mem_neighbourhood_component haf]

/-! ### Weighted telescoping -/

/-- P2:L3640–3643: Cauchy–Schwarz with the weights `2^t`. -/
theorem sq_norm_sum_le_two_pow (a : ℕ → ℂ) (len : ℕ) :
    ‖∑ s ∈ Finset.range len, a s‖ ^ 2 ≤ ∑ s ∈ Finset.range len, 2 ^ (s + 1) * ‖a s‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos len with rfl | hlen
  · simp
  set w : ℕ → ℝ := fun s => (1 / 2) ^ (s + 1) with hw
  have hw0 : ∀ s ∈ Finset.range len, 0 < w s := fun s _ => by positivity
  have hW0 : 0 < ∑ s ∈ Finset.range len, w s :=
    Finset.sum_pos hw0 ⟨0, Finset.mem_range.mpr hlen⟩
  have hW1 : ∑ s ∈ Finset.range len, w s ≤ 1 := by
    have he : ∑ s ∈ Finset.range len, w s = 1 / 2 * ∑ s ∈ Finset.range len, (1 / 2 : ℝ) ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => pow_succ' _ _
    have := sum_geometric_two_le len
    linarith
  have h1 := Finset.sq_sum_div_le_sum_sq_div (Finset.range len) (fun s => ‖a s‖) hw0
  have h2 : ‖∑ s ∈ Finset.range len, a s‖ ^ 2 ≤ (∑ s ∈ Finset.range len, ‖a s‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  refine h2.trans (((le_div_iff₀ hW0).mpr
    (mul_le_of_le_one_right (sq_nonneg _) hW1)).trans (h1.trans_eq ?_))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hw]
  simp only [one_div, inv_pow, div_inv_eq_mul]
  ring

/-- The squared change along the `t`-th failure of a prefix, zero when it does not occur. -/
noncomputable def prefCost (o : PrefixOrder h) (f : Config X n → ℂ) (t : ℕ) (j : J)
    (z : State X Y n × h.Word) : ℝ := by
  classical
  exact if o.occurs h t j z.2 then ‖f (o.pair h t j z).1 - f (o.pair h t j z).2‖ ^ 2 else 0

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem prefCost_nonneg (o : PrefixOrder h) (f : Config X n → ℂ) (t : ℕ) (j : J)
    (z : State X Y n × h.Word) : 0 ≤ prefCost h o f t j z := by
  unfold prefCost
  split
  · exact sq_nonneg _
  · exact le_rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The squared change under one omitted history, by the increments along its failures. -/
theorem sq_norm_change_le (hloc : ∀ j, (h.rules j).Local) {o : PrefixOrder h}
    (hgood : PrefixOrder.Good h o) {g : h.Word} (hg : g.Valid) (hu : g.1.1 = Finset.univ)
    {m : J} (hm : m ∈ g.1.failures) (f : Config X n → ℂ) (r : State X Y n) :
    ‖f r.1 - f (runState r (componentWord h g m).attempts).1‖ ^ 2 ≤
      ∑ s ∈ Finset.range h.budget, ∑ j ∈ g.component m,
        2 ^ (s + 1) * prefCost h o f (s + 1) j (r, g) := by
  classical
  obtain ⟨hnd, hmemo, hsame, -, -⟩ := hgood g hg hu m
  set l := o g m with hl
  set x : ℕ → ℂ := fun s => f (runState r ((l.take s).map g.attempt)).1 with hx
  have h0 : x 0 = f r.1 := by simp [hx, runState]
  have hlast : x l.length = f (runState r (componentWord h g m).attempts).1 := by
    simp only [hx, List.take_length]
    rw [hl, runState_order h hloc hgood hg hu hm]
  have htel : ∑ s ∈ Finset.range l.length, (x s - x (s + 1)) =
      f r.1 - f (runState r (componentWord h g m).attempts).1 := by
    rw [Finset.sum_range_sub', h0, hlast]
  have hlen : l.length ≤ h.budget := by
    have := hnd.length_le_card
    rw [Fintype.card_fin] at this
    exact this.trans (Nat.le_of_lt_succ g.1.2.1.isLt)
  have hnonneg : ∀ s, ∀ j ∈ g.component m,
      0 ≤ 2 ^ (s + 1) * prefCost h o f (s + 1) j (r, g) := fun s j _ =>
    mul_nonneg (by positivity) (prefCost_nonneg _ _ _ _ _ _)
  rw [← htel]
  refine (sq_norm_sum_le_two_pow _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun s hs => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen)
      fun s _ _ => Finset.sum_nonneg (hnonneg s))
  have hs' : s < l.length := Finset.mem_range.mp hs
  set i := getElem l s hs' with hi
  have hil : i ∈ l := List.getElem_mem hs'
  set j := (g.attempt i).1 with hj
  have hjc : j ∈ g.component m := ((hmemo i).1 hil).2.1
  have hoj : o g j = l := hsame j hjc
  have hocc : o.occurs h (s + 1) j g := by
    refine ⟨Nat.succ_pos _, i, ?_, hj.symm⟩
    rw [hoj, Nat.add_sub_cancel]
    exact List.getElem?_eq_getElem hs'
  have hval : prefCost h o f (s + 1) j (r, g) = ‖x s - x (s + 1)‖ ^ 2 := by
    unfold prefCost
    rw [ite_eq_left hocc]
    simp only [PrefixOrder.pair, PrefixOrder.before, PrefixOrder.after, hoj, Nat.add_sub_cancel, hx]
  rw [← hval]
  exact Finset.single_le_sum (hnonneg s) hjc

/-! ### The removal sum of a complete run -/

/-- The integrand of the removal form at the block `o`, on the endpoint and its collection. -/
noncomputable def removalTerm (u : ℝ) (o : Site R R) (f : Config X n → ℂ)
    (z : State X Y n × h.Collection) : ℝ :=
  ∑ j, Sum.elim (fun _ => 0) (spatialWeight h o u) (z.2 j) *
    ‖f (Collection.undo z.2 z.1).1 - f (Collection.undo (Collection.erase z.2 j) z.1).1‖ ^ 2

/-- The weight at `o` of the blocks moved by a label. -/
noncomputable def labelWeight (u : ℝ) (o : Site R R) (j : J) : ℝ :=
  Real.exp (-u * ((h.rules j).moving.sup (siteDist o) : ℕ))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem removalTerm_nonneg (u : ℝ) (o : Site R R) (f : Config X n → ℂ)
    (z : State X Y n × h.Collection) : 0 ≤ removalTerm h u o f z := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
  cases z.2 j with
  | inl _ => exact le_rfl
  | inr g => exact (Real.exp_pos _).le

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- P2:L3644: the weight of a history is at most the weight of each of its labels. -/
theorem spatialWeight_le_labelWeight (hloc : ∀ j, (h.rules j).Local) {u : ℝ} (hu : 0 ≤ u)
    (o : Site R R) (g : h.Word) {m j : J} (hj : j ∈ g.component m) :
    spatialWeight h o u (componentWord h g m) ≤ labelWeight h u o j := by
  have hsub : (h.rules j).moving ⊆ (componentWord h g m).sites := by
    refine (hloc j).1.trans fun x hx => Finset.mem_biUnion.mpr ⟨j, ?_, hx⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, self_mem_neighbours j⟩
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hu))
  exact_mod_cast Finset.sup_mono hsub

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The removal sum at the end of a complete run, by the increments of its prefixes. -/
theorem removalTerm_finish_le (hloc : ∀ j, (h.rules j).Local) {o : PrefixOrder h}
    (hgood : PrefixOrder.Good h o) {g : h.Word} (hg : g.Valid) (hu : g.1.1 = Finset.univ)
    {u : ℝ} (hu0 : 0 ≤ u) (y : Site R R) (f : Config X n → ℂ) (r : State X Y n) :
    removalTerm h u y f (g.finish r) ≤
      ∑ s ∈ Finset.range h.budget, ∑ j : J,
        2 ^ (s + 1) * labelWeight h u y j * prefCost h o f (s + 1) j (r, g) := by
  classical
  set a : ℕ → J → ℝ := fun s j =>
    2 ^ (s + 1) * labelWeight h u y j * prefCost h o f (s + 1) j (r, g) with ha
  have ha0 : ∀ s j, 0 ≤ a s j := fun s j =>
    mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (prefCost_nonneg _ _ _ _ _ _)
  have hmember : removalTerm h u y f (g.finish r) = ∑ m ∈ members g.collection,
      spatialWeight h y u (componentWord h g m) *
        ‖f r.1 - f (runState r (componentWord h g m).attempts).1‖ ^ 2 := by
    unfold removalTerm Word.finish
    dsimp only
    rw [← Finset.sum_subset (Finset.subset_univ (members g.collection))]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [collection_eq h hm, undo_collection_runState hloc hg,
        undo_erase_collection h hloc hg hm]
      rfl
    · intro j _ hj
      rcases hc : g.collection j with _ | w
      · simp
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hc]; rfl⟩) hj
  have hone : ∀ m ∈ members g.collection,
      spatialWeight h y u (componentWord h g m) *
        ‖f r.1 - f (runState r (componentWord h g m).attempts).1‖ ^ 2 ≤
      ∑ j ∈ g.component m, ∑ s ∈ Finset.range h.budget, a s j := by
    intro m hm
    have hmf := ((mem_members_collection g m).mp hm).1
    have h1 := sq_norm_change_le h hloc hgood hg hu hmf f r
    refine (mul_le_mul_of_nonneg_left h1 (show 0 ≤ spatialWeight h y u (componentWord h g m) from
      (Real.exp_pos _).le)).trans ?_
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hw := spatialWeight_le_labelWeight h hloc hu0 y g hj
    rw [ha]
    calc spatialWeight h y u (componentWord h g m) *
          (2 ^ (s + 1) * prefCost h o f (s + 1) j (r, g))
        ≤ labelWeight h u y j * (2 ^ (s + 1) * prefCost h o f (s + 1) j (r, g)) :=
          mul_le_mul_of_nonneg_right hw
            (mul_nonneg (by positivity) (prefCost_nonneg _ _ _ _ _ _))
      _ = _ := by ring
  have hdisj : ((members g.collection : Finset J) : Set J).PairwiseDisjoint g.component := by
    intro m hm m' hm' hne
    refine Finset.disjoint_left.mpr fun j hj hj' => hne ?_
    have hjf := ((mem_component g m j).mp hj).1
    exact ((mem_component_iff_root hjf hm).mp hj).symm.trans
      ((mem_component_iff_root hjf hm').mp hj')
  rw [hmember, Finset.sum_comm]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun j _ _ => Finset.sum_nonneg fun s _ => ha0 s j

end SigmaModel.GradInitialRemoval
