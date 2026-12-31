module

public import SigmaModel.Statements.Hist.Locality

/-!
# Same-grid retained histories, P2:L2176–2179

Local factors depend on the union of the word's patches. Undoing retained
words preserves agreement and changes the state only inside that union.
-/

public section

namespace SigmaModel.HistoryLocalAgreement

open Hist Compact
noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}
  {B : Finset (Site R R)} {r r' : State X Y n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
private theorem blockwise_agree (f : State X Y n → State X Y n)
    (hf : Blockwise d.block d.obsBlock f) (h : d.Agree B r r') :
    d.Agree B (f r) (f r') := by
  intro z hz
  have hxy := hf (d.blockOf z) r r'
    (fun x hx => h (Sum.inl x) (by simpa [StepData.blockOf, hx] using hz))
    (fun y hy => h (Sum.inr y) (by simpa [StepData.blockOf, hy] using hz))
  cases z with
  | inl x => exact hxy.1 x rfl
  | inr y => exact hxy.2 y rfl

omit [DecidableEq X] [DecidableEq Y] in
private theorem inverse_attempt_agree (hd : RuleProperties d C P c₀ cPath)
    (a : Attempt d.rules) (h : d.Agree B r r') :
    d.Agree B ((attemptMap a).symm r) ((attemptMap a).symm r') := by
  rcases a with ⟨j, _ | mark⟩
  · simpa [attemptMap] using h
  · exact blockwise_agree _ (hd.blockMap j mark).2 h

omit [DecidableEq X] [DecidableEq Y] in
private theorem inverse_attempt_fixed (hd : RuleProperties d C P c₀ cPath)
    (a : Attempt d.rules) (z : X ⊕ Y) (hz : d.blockOf z ∉ (d.rules a.1).patch) :
    joinState ((attemptMap a).symm r) z = joinState r z := by
  rcases a with ⟨j, _ | mark⟩
  · simp [attemptMap]
  · let u := ((d.rules j).map mark).symm r
    have hv : (d.rules j).map mark u = r := Equiv.apply_symm_apply _ _
    have hm : d.blockOf z ∉ (d.rules j).moving := fun h => hz ((hd.locality j).1 h)
    cases z with
    | inl x =>
      have h := (hd.locality j).2.1 u mark x hm
      rw [hv] at h
      exact h.symm
    | inr y =>
      have h := (hd.locality j).2.2.1 u mark y hm
      rw [hv] at h
      exact h.symm

omit [DecidableEq X] [DecidableEq Y] in
private theorem inverse_list_agree (hd : RuleProperties d C P c₀ cPath)
    (w : List (Attempt d.rules)) (h : d.Agree B r r') :
    d.Agree B (w.foldl (fun z a => (attemptMap a).symm z) r)
      (w.foldl (fun z a => (attemptMap a).symm z) r') := by
  induction w generalizing r r' with
  | nil => exact h
  | cons a w ih => exact ih (inverse_attempt_agree hd a h)

omit [DecidableEq X] [DecidableEq Y] in
private theorem inverse_list_fixed (hd : RuleProperties d C P c₀ cPath)
    (w : List (Attempt d.rules)) (z : X ⊕ Y)
    (hz : ∀ a ∈ w, d.blockOf z ∉ (d.rules a.1).patch) :
    joinState (w.foldl (fun u a => (attemptMap a).symm u) r) z = joinState r z := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    exact (ih (fun b hb => hz b (List.mem_cons_of_mem _ hb))).trans
      (inverse_attempt_fixed hd a z (hz a List.mem_cons_self))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem pending_subset (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  unfold Word.pending
  have preserve {S : Type} {T : Type} (p : S → Prop) (f : S → T → S)
      (hf : ∀ s a, p s → p (f s a)) (s : S) (w : List T) (hs : p s) :
      p (w.foldl f s) := by
    induction w generalizing s with
    | nil => exact hs
    | cons a w ih => exact ih _ (hf s a hs)
  refine preserve (fun S : Finset J => S ⊆ g.1.1) _ ?_ _ _ (Finset.Subset.rfl)
  intro S a hS
  cases a.2
  · exact (Finset.erase_subset _ _).trans hS
  · exact Finset.union_subset hS Finset.inter_subset_right

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem attempt_patch_subset (g : d.Word) (hg : g.Valid) (i : Fin g.1.2.1.val) :
    (d.rules (g.attempt i).1).patch ⊆ g.sites := by
  intro x hx
  exact Finset.mem_biUnion.mpr
    ⟨_, pending_subset g i.val (hg.2.1 i).1, hx⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem moving_label_pending (g : d.Word) (hg : g.IsHistory d.cap) {j : J}
    (hj : j ∈ g.1.failures) : j ∈ g.1.1 := by
  rw [hg.2.2.1]
  exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_self _ _⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem cutoff_patch_subset (hd : RuleProperties d C P c₀ cPath)
    (g : d.Word) (hg : g.IsHistory d.cap) {z : X ⊕ Y} (hz : z ∈ d.cutoffsFor g) :
    d.cutoffPatch z ⊆ g.sites := by
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨hxz, hxg⟩ := Finset.mem_inter.mp hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxg
  exact (hd.cutoffPatch z j ⟨x, Finset.mem_inter.mpr ⟨hxz, hxj⟩⟩).trans
    (fun y hy => Finset.mem_biUnion.mpr ⟨j, moving_label_pending g hg hj, hy⟩)

omit [DecidableEq X] [DecidableEq Y] in
theorem localWeight_eq_of_agree (hd : RuleProperties d C P c₀ cPath)
    (g : d.Word) (hg : g.IsHistory d.cap) (h : d.Agree g.sites r r') :
    d.localWeight g r = d.localWeight g r' := by
  classical
  have hp (i : ℕ) : d.Agree g.sites (d.preTest g r i) (d.preTest g r' i) :=
    inverse_list_agree hd _ h
  have hj : d.jacobian g r = d.jacobian g r' := by
    unfold StepData.jacobian
    apply Finset.prod_congr rfl
    intro i _
    split
    · rfl
    · exact hd.jacLocal _ _ _ _ (fun z hz => hp _ z (attempt_patch_subset g hg.1 i hz))
  have ha (i : Fin g.1.2.1.val) : d.attemptDensity g r i = d.attemptDensity g r' i := by
    have hf := (hd.locality (g.attempt i).1).2.2.2 _ _
      (fun x hx => hp i.val (Sum.inl x) (attempt_patch_subset g hg.1 i hx))
      (fun y hy => hp i.val (Sum.inr y) (attempt_patch_subset g hg.1 i hy))
    unfold StepData.attemptDensity
    split
    · exact hf.1
    · exact hf.2.1 _
  unfold StepData.localWeight
  rw [hj]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun i _ => by split <;> simp [ha]
  · refine Finset.prod_congr rfl fun z hz => hd.cutoffLocal z _ _ ?_
    exact fun a ha => inverse_list_agree hd g.attempts.reverse h a
      (cutoff_patch_subset hd g hg hz ha)

omit [DecidableEq X] [DecidableEq Y] in
theorem undo_agree (hd : RuleProperties d C P c₀ cPath) (γ : d.Collection)
    (h : d.Agree B r r') : d.Agree B (Collection.undo γ r) (Collection.undo γ r') := by
  unfold Collection.undo
  generalize memberList γ = w
  induction w generalizing r r' with
  | nil => exact h
  | cons g w ih => exact ih (inverse_list_agree hd g.attempts.reverse h)

omit [DecidableEq X] [DecidableEq Y] in
theorem undo_fixed (hd : RuleProperties d C P c₀ cPath) (γ : d.Collection)
    (hγ : ∀ g ∈ memberList γ, g.Valid ∧ g.sites ⊆ B) :
    d.Agree (Finset.univ \ B) r (Collection.undo γ r) := by
  intro z hz
  have hzB := (Finset.mem_sdiff.mp hz).2
  unfold Collection.undo
  generalize memberList γ = w at hγ ⊢
  induction w generalizing r with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hv, hs⟩ := hγ g List.mem_cons_self
    have he : joinState (g.undo r) z = joinState r z := by
      apply inverse_list_fixed hd
      intro a ha haz
      rw [List.mem_reverse, Word.attempts, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hzB (hs (attempt_patch_subset g hv i haz))
    exact he.symm.trans (ih (fun b hb => hγ b (List.mem_cons_of_mem _ hb)))

end
end SigmaModel.HistoryLocalAgreement
