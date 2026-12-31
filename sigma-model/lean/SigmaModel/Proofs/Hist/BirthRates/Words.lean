module

public import SigmaModel.Proofs.Hist.BirthRates.Moves

/-!
# Facts on one history word (for `HistoryBirthRates`, P2:L2022–2045)

Attempt labels, invariance of the local weight under a compatible history, the bound of the
local weight by the number of failures and the descent along the inverse word.
-/

public section

namespace SigmaModel.HistoryBirthRates

open Hist Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ}

/-! ### Labels -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem isSome_attempt {g : d.Word} (hg : g.Valid) (i : Fin g.1.2.1.val) :
    (g.attempt i).2.isSome = (g.1.2.2 i).2 := (hg.2.1 i).2.1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_subset (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  classical
  unfold Word.pending
  refine List.foldlRecOn (motive := fun A => A ⊆ g.1.1) _ _ Finset.Subset.rfl
    fun A hA a _ => ?_
  split
  · exact (Finset.erase_subset _ _).trans hA
  · exact Finset.union_subset hA Finset.inter_subset_right

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem label_mem {g : d.Word} (hg : g.Valid) (i : Fin g.1.2.1.val) :
    (g.attempt i).1 ∈ g.1.1 := pending_subset g _ (hg.2.1 i).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem fail_label {g : d.Word} (hg : g.Valid) :
    ∀ a ∈ g.attempts, a.2.isSome = true → a.1 ∈ g.1.failures := by
  classical
  intro a ha h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  rw [isSome_attempt hg] at h
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failures_subset {g : d.Word} (hg : g.IsHistory d.cap) : g.1.failures ⊆ g.1.1 := by
  classical
  intro j hj
  rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨j, hj, by simp [neighbours]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem patch_subset_sites (g : d.Word) {j : J} (hj : j ∈ g.1.1) :
    (d.rules j).patch ⊆ g.sites :=
  Finset.subset_biUnion_of_mem (fun k => (d.rules k).patch) hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failures_patch {g : d.Word} (hg : g.IsHistory d.cap) :
    ∀ j ∈ g.1.failures, (d.rules j).patch ⊆ g.sites := fun _ hj =>
  patch_subset_sites g (failures_subset hg hj)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem moving_subset_sites (hl : ∀ j, (d.rules j).Local) {g : d.Word}
    (hg : g.IsHistory d.cap) : g.moving ⊆ g.sites :=
  Finset.biUnion_subset.mpr fun j hj => (hl j).1.trans (failures_patch hg j hj)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem count_pos {g : d.Word} (hg : g.IsHistory d.cap) : 1 ≤ g.1.count := by
  classical
  obtain ⟨j, hj⟩ := hg.2.1.1
  obtain ⟨i, hi, -⟩ := Finset.mem_image.mp hj
  exact Finset.card_pos.mpr ⟨i, hi⟩

/-! ### Compatible histories -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem moving_disjoint_patch (hl : ∀ j, (d.rules j).Local) {g h : d.Word}
    (hh : h.IsHistory d.cap) (hc : g.compatible h) :
    ∀ j ∈ h.1.failures, ∀ k ∈ g.1.1, Disjoint (d.rules j).moving (d.rules k).patch := by
  classical
  intro j hj k hk
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  refine Finset.disjoint_left.mp hc hk ?_
  rw [hh.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  refine ⟨j, hj, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
  intro hempty
  have : x ∈ (d.rules j).patch ∩ (d.rules k).patch :=
    Finset.mem_inter.mpr ⟨(hl j).1 hx, hx'⟩
  rw [hempty] at this
  exact Finset.notMem_empty x this

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem sites_not_moving (hl : ∀ j, (d.rules j).Local) {g h : d.Word}
    (hh : h.IsHistory d.cap) (hc : g.compatible h) {x : Site R R} (hx : x ∈ g.sites) :
    ∀ j ∈ h.1.failures, x ∉ (d.rules j).moving := by
  intro j hj hm
  obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (moving_disjoint_patch hl hh hc j hj k hk) hm hxk

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A compatible history does not change anything on the sites of `g`. -/
theorem undo_agree_sites (hl : ∀ j, (d.rules j).Local) {g h : d.Word}
    (hh : h.IsHistory d.cap) (hc : g.compatible h) (r : State X Y n) :
    d.Agree g.sites (h.undo r) r := fun z hz =>
  back_outside hl h.1.failures h.attempts.reverse
    (fun a ha => fail_label hh.1 a (List.mem_reverse.mp ha)) r z
    (sites_not_moving hl hh hc hz)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undo_outside (hl : ∀ j, (d.rules j).Local) {g : d.Word} (hg : g.IsHistory d.cap)
    (r : State X Y n) (z : X ⊕ Y) (hz : d.blockOf z ∉ g.moving) :
    joinState (g.undo r) z = joinState r z :=
  back_outside hl g.1.failures g.attempts.reverse
    (fun a ha => fail_label hg.1 a (List.mem_reverse.mp ha)) r z
    fun j hj h => hz (Finset.mem_biUnion.mpr ⟨j, hj, h⟩)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undo_comm (hl : ∀ j, (d.rules j).Local) {g h : d.Word} (hg : g.IsHistory d.cap)
    (hh : h.IsHistory d.cap) (hc : g.compatible h) (r : State X Y n) :
    g.undo (h.undo r) = h.undo (g.undo r) := by
  refine back_comm hl _ _ (fun a ha b hb ha' hb' => ?_) r
  have haf := fail_label hg.1 a (List.mem_reverse.mp ha) ha'
  have hbf := fail_label hh.1 b (List.mem_reverse.mp hb) hb'
  have hc' : h.compatible g := Disjoint.symm hc
  exact ⟨moving_disjoint_patch hl hg hc' _ haf _ (failures_subset hh hbf),
    moving_disjoint_patch hl hh hc _ hbf _ (failures_subset hg haf)⟩

/-! ### The local weight -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem preTest_agree (hl : ∀ j, (d.rules j).Local) {g : d.Word}
    (hg : g.IsHistory d.cap) {r r' : State X Y n} (hr : d.Agree g.sites r r') (i : ℕ) :
    d.Agree g.sites (d.preTest g r i) (d.preTest g r' i) :=
  back_agree hl g.1.failures _
    (fun a ha => fail_label hg.1 a (List.mem_of_mem_drop (List.mem_reverse.mp ha)))
    g.sites (failures_patch hg) hr

omit [DecidableEq X] [DecidableEq Y] in
/-- The local weight of `g` does not see a compatible history. -/
theorem localWeight_undo (hp : RuleProperties d C P c₀ cPath) {g h : d.Word}
    (hg : g.IsHistory d.cap) (hh : h.IsHistory d.cap) (hc : g.compatible h)
    (r : State X Y n) : d.localWeight g (h.undo r) = d.localWeight g r := by
  classical
  have hl := hp.locality
  have hr := undo_agree_sites hl hh hc r
  have hpre := preTest_agree hl hg hr
  have hpatch : ∀ (i : Fin g.1.2.1.val) (k : ℕ),
      d.Agree (d.rules (g.attempt i).1).patch (d.preTest g (h.undo r) k) (d.preTest g r k) :=
    fun i k => agree_mono (patch_subset_sites g (label_mem hg.1 i)) (hpre k)
  have h1 : d.jacobian g (h.undo r) = d.jacobian g r := by
    unfold StepData.jacobian
    refine Finset.prod_congr rfl fun i _ => ?_
    split
    · rfl
    · exact hp.jacLocal _ _ _ _ (hpatch i (i.val + 1))
  have h2 : ∀ i, d.attemptDensity g (h.undo r) i = d.attemptDensity g r i := by
    intro i
    unfold StepData.attemptDensity
    split
    · exact (pass_fail_eq (hl _) (hpatch i i.val)).1
    · exact (pass_fail_eq (hl _) (hpatch i i.val)).2 _
  have h3 : ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo (h.undo r)) =
      ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r) := by
    refine Finset.prod_congr rfl fun z hz => hp.cutoffLocal z _ _ (agree_mono ?_ (hpre 0))
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨hxz, hxg⟩ := Finset.mem_inter.mp hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxg
    exact (hp.cutoffPatch z j ⟨x, Finset.mem_inter.mpr ⟨hxz, hxj⟩⟩).trans
      (failures_patch hg j hj)
  unfold StepData.localWeight
  rw [h1, h3]
  simp only [h2]

omit [DecidableEq X] [DecidableEq Y] in
private theorem attemptDensity_bounds (hp : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.Valid) (r : State X Y n) (i : Fin g.1.2.1.val) :
    0 ≤ d.attemptDensity g r i ∧
      d.attemptDensity g r i ≤ if (g.1.2.2 i).2 = true then C else 1 := by
  obtain ⟨-, -, -, -, -, -, -, hpass, hfail, -⟩ := hp.normalized (g.attempt i).1
  rw [← isSome_attempt hg i]
  unfold StepData.attemptDensity
  split
  · rename_i h
    rw [ite_eq_right (by simp [h])]
    exact hpass _
  · rename_i m h
    rw [ite_eq_left (by simp [h])]
    exact ⟨hfail (_, m), hp.failBound _ _ m⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem jacobian_bounds (hp : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.Valid) (r : State X Y n) :
    0 ≤ d.jacobian g r ∧ d.jacobian g r ≤ C ^ g.1.count := by
  classical
  have h0 : ∀ j mark s, 0 ≤ d.invJac j mark s := fun j m s => ((hp.jacobian j m).2.2 s).1.le
  unfold StepData.jacobian
  refine ⟨Finset.prod_nonneg fun i _ => ?_, ?_⟩
  · split
    · exact zero_le_one
    · exact h0 _ _ _
  refine (Finset.prod_le_prod₀ (g := fun i => if (g.1.2.2 i).2 = true then C else 1)
    (fun i _ => ?_) fun i _ => ?_).trans_eq ?_
  · split
    · exact zero_le_one
    · exact h0 _ _ _
  · rw [← isSome_attempt hg i]
    split
    · rename_i h
      rw [ite_eq_right (by simp [h])]
    · rename_i m h
      rw [ite_eq_left (by simp [h])]
      exact ((hp.jacobian _ m).2.2 _).2
  · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The local weight is at most `C ^ (2 k)`. -/
theorem localWeight_le (hp : RuleProperties d C P c₀ cPath) {g : d.Word} (hg : g.Valid)
    (r : State X Y n) : d.localWeight g r ≤ C ^ (2 * g.1.count) := by
  classical
  have hC : 1 ≤ C := hp.positive.1
  unfold StepData.localWeight
  have hD : ∀ i : Fin g.1.2.1.val,
      0 ≤ (if d.last g i then 1 else d.attemptDensity g r i) ∧
      (if d.last g i then 1 else d.attemptDensity g r i) ≤
        if (g.1.2.2 i).2 = true then C else 1 := by
    intro i
    have h := attemptDensity_bounds hp hg r i
    split_ifs at h ⊢ <;> constructor <;> linarith [h.1, h.2]
  have h2 : ∏ i : Fin g.1.2.1.val, (if d.last g i then 1 else d.attemptDensity g r i) ≤
      C ^ g.1.count := by
    refine (Finset.prod_le_prod₀ (fun i _ => (hD i).1) fun i _ => (hD i).2).trans_eq ?_
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  have h3 : ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r) ≤ 1 :=
    Finset.prod_le_one₀ (fun z _ => ((hp.cutoff z).2.2 _).1) fun z _ => ((hp.cutoff z).2.2 _).2
  have h1 := jacobian_bounds hp hg r
  rw [two_mul, pow_add]
  refine (mul_le_of_le_one_right (mul_nonneg h1.1 (Finset.prod_nonneg fun i _ => (hD i).1))
    h3).trans ?_
  exact mul_le_mul h1.2 h2 (Finset.prod_nonneg fun i _ => (hD i).1) (pow_nonneg (by linarith) _)

/-! ### Descent along the inverse word -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem pending_succ (g : d.Word) (i : Fin g.1.2.1.val) :
    g.pending (i.val + 1) = match (g.attempt i).2 with
      | none => (g.pending i.val).erase (g.attempt i).1
      | some _ => g.pending i.val ∪ (neighbours d.rules (g.attempt i).1 ∩ g.1.1) := by
  classical
  have h : i.val < g.attempts.length := by simp [Word.attempts]
  have he : g.attempts[i.val] = g.attempt i := by simp [Word.attempts]
  unfold Word.pending
  rw [List.take_succ_eq_append_getElem h, List.foldl_append, he]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> split <;> simp_all

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A failed attempt is followed by another attempt of the same label. -/
private theorem not_last {g : d.Word} (hg : g.Valid) (i : Fin g.1.2.1.val)
    (hi : (g.1.2.2 i).2 = true) : ¬d.last g i := by
  classical
  intro hlast
  have key : ∀ k, i.val + 1 ≤ k → k ≤ g.1.2.1.val → (g.attempt i).1 ∈ g.pending k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have hs : (g.attempt i).2.isSome = true := (isSome_attempt hg i).trans hi
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
      rw [pending_succ, hm]
      refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, label_mem hg i⟩)
      simp [neighbours]
    | succ k hk ih =>
      intro hk'
      have hkl : k < g.1.2.1.val := by omega
      have hne : (g.attempt ⟨k, hkl⟩).1 ≠ (g.attempt i).1 :=
        hlast ⟨k, hkl⟩ (show i.val < k by omega)
      rw [pending_succ g ⟨k, hkl⟩]
      split
      · exact Finset.mem_erase.mpr ⟨hne.symm, ih hkl.le⟩
      · exact Finset.mem_union_left _ (ih hkl.le)
  have h := key g.1.2.1.val i.isLt le_rfl
  rw [hg.2.2] at h
  exact Finset.notMem_empty _ h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem preTest_step (g : d.Word) (r : State X Y n) (i : Fin g.1.2.1.val) :
    d.preTest g r i.val = (attemptMap (g.attempt i)).symm (d.preTest g r (i.val + 1)) := by
  have h : i.val < g.attempts.length := by simp [Word.attempts]
  have he : g.attempts[i.val] = g.attempt i := by simp [Word.attempts]
  unfold StepData.preTest
  rw [List.drop_eq_getElem_cons h, List.reverse_cons, List.foldl_append, he]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- Every failure of the inverse word raises the energy by at least `c₀`. -/
theorem undo_descent (hp : RuleProperties d C P c₀ cPath) {g : d.Word} (hg : g.Valid)
    {r : State X Y n} (hr : r ∈ d.chart) (ha : 0 < d.localWeight g r) :
    g.undo r ∈ d.chart ∧ d.energy r + c₀ * g.1.count ≤ d.energy (g.undo r) := by
  classical
  have hfail : ∀ i : Fin g.1.2.1.val, (g.1.2.2 i).2 = true → d.attemptDensity g r i ≠ 0 := by
    intro i hi h0
    refine ha.ne' ?_
    unfold StepData.localWeight
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero, zero_mul]
    rw [ite_eq_right (not_last hg i hi), h0]
  set F : Finset (Fin g.1.2.1.val) := Finset.univ.filter fun i => (g.1.2.2 i).2 = true with hF
  have key : ∀ k ≤ g.1.2.1.val, d.preTest g r k ∈ d.chart ∧
      d.energy r + c₀ * (F.filter fun i => k ≤ i.val).card ≤ d.energy (d.preTest g r k) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      have h1 : d.preTest g r g.1.2.1.val = r := by
        unfold StepData.preTest
        rw [List.drop_of_length_le (by simp [Word.attempts])]
        rfl
      have h2 : (F.filter fun i => g.1.2.1.val ≤ i.val) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ => by omega
      rw [h1, h2]
      simp [hr]
    | of_succ k hk ih =>
      set i : Fin g.1.2.1.val := ⟨k, hk⟩ with hi
      have hstep : d.preTest g r k = (attemptMap (g.attempt i)).symm (d.preTest g r (k + 1)) :=
        preTest_step g r i
      have hsome := isSome_attempt hg i
      rcases ho : (g.attempt i).2 with _ | m
      · have hbit : (g.1.2.2 i).2 = false := by rw [← hsome, ho]; rfl
        have h1 : d.preTest g r k = d.preTest g r (k + 1) := by
          rw [hstep]
          unfold attemptMap
          rw [ho]
          rfl
        have h2 : (F.filter fun i' => k ≤ i'.val) = F.filter fun i' => k + 1 ≤ i'.val := by
          refine Finset.filter_congr fun i' hi' => ⟨fun h => ?_, fun h => by omega⟩
          rcases h.lt_or_eq with h | h
          · exact h
          · have : i' = i := Fin.ext h.symm
            rw [this, hF, Finset.mem_filter, hbit] at hi'
            exact absurd hi'.2 Bool.false_ne_true
        rw [h1, h2]
        exact ih
      · have hbit : (g.1.2.2 i).2 = true := by rw [← hsome, ho]; rfl
        have h1 : d.preTest g r k =
            ((d.rules (g.attempt i).1).map m).symm (d.preTest g r (k + 1)) := by
          rw [hstep]
          unfold attemptMap
          rw [ho]
        have h2 : (d.rules (g.attempt i).1).map m (d.preTest g r k) = d.preTest g r (k + 1) := by
          rw [h1, Equiv.apply_symm_apply]
        have hfk : 0 < (d.rules (g.attempt i).1).fail (d.preTest g r k, m) := by
          have hne := hfail i hbit
          have he : d.attemptDensity g r i =
              (d.rules (g.attempt i).1).fail (d.preTest g r k, m) := by
            unfold StepData.attemptDensity
            rw [ho]
          rw [he] at hne
          obtain ⟨-, -, -, -, -, -, -, -, hnn, -⟩ := hp.normalized (g.attempt i).1
          exact lt_of_le_of_ne (hnn _) hne.symm
        have hsupp : (d.preTest g r k, m) ∈ (d.rules (g.attempt i).1).support :=
          subset_closure hfk
        have hdes := hp.descent _ m _ hsupp (Or.inr (h2 ▸ ih.1))
        refine ⟨hdes.1, ?_⟩
        have hcard : (F.filter fun i' => k ≤ i'.val).card =
            (F.filter fun i' => k + 1 ≤ i'.val).card + 1 := by
          have : (F.filter fun i' => k ≤ i'.val) =
              insert i (F.filter fun i' => k + 1 ≤ i'.val) := by
            ext i'
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨h, h'⟩
              rcases h'.lt_or_eq with h' | h'
              · exact Or.inr ⟨h, h'⟩
              · exact Or.inl (Fin.ext h'.symm)
            · rintro (rfl | ⟨h, h'⟩)
              · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩, le_rfl⟩
              · exact ⟨h, by omega⟩
          rw [this, Finset.card_insert_of_notMem]
          intro h
          exact Nat.not_succ_le_self k (Finset.mem_filter.mp h).2
        have h3 := hdes.2.2
        rw [h2] at h3
        rw [hcard]
        push_cast
        linarith [ih.2]
  have h := key 0 (Nat.zero_le _)
  have h0 : (F.filter fun i => 0 ≤ i.val) = F :=
    Finset.filter_true_of_mem fun i _ => Nat.zero_le _
  rw [h0] at h
  exact h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem moving_card_le (hm : ∀ j, ((d.rules j).moving.card : ℝ) ≤ C) (hC : 0 ≤ C)
    (g : d.Word) : (g.moving.card : ℝ) ≤ C * g.1.count := by
  classical
  have h1 : (g.moving.card : ℝ) ≤ ∑ j ∈ g.1.failures, ((d.rules j).moving.card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have h2 : g.1.failures.card ≤ g.1.count := Finset.card_image_le
  calc (g.moving.card : ℝ) ≤ ∑ _j ∈ g.1.failures, C := h1.trans (Finset.sum_le_sum fun j _ => hm j)
    _ = C * g.1.failures.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ C * g.1.count := by gcongr

end SigmaModel.HistoryBirthRates
