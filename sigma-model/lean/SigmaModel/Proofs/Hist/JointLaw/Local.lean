module

public import SigmaModel.Proofs.Hist.JointLaw.Codes
public import SigmaModel.Defs.Hist.Hypotheses

/-!
# p.cpt.history/joint, locality of the inverse moves (P2:L1835–1845, L1847–1857)

Both a move and its inverse change only the moving sites and read only the
patch. Hence a run restricted to the closed neighbourhood of a component is
undone there as in the full run.
-/

@[expose] public section

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
variable (d : StepData X Y (Site R R) J n)

/-- Undo a list of attempts, the last one first. -/
def undoList (L : List (Attempt d.rules)) (r : State X Y n) : State X Y n :=
  L.foldr (fun a z => (attemptMap a).symm z) r

section

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R]

lemma word_undo (g : d.Word) (r : State X Y n) : g.undo r = undoList d g.attempts r := by
  unfold Word.undo undoList
  rw [List.foldl_reverse]

lemma preTest_eq (g : d.Word) (r : State X Y n) (i : ℕ) :
    d.preTest g r i = undoList d (g.attempts.drop i) r := by
  unfold StepData.preTest undoList
  rw [List.foldl_reverse]

lemma runState_undoList (L : List (Attempt d.rules)) (r : State X Y n) :
    runState (undoList d L r) L = r := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change runState (attemptMap a ((attemptMap a).symm (undoList d L r))) L = r
    rw [Equiv.apply_symm_apply]
    exact ih

lemma undoList_runState (L : List (Attempt d.rules)) :
    ∀ w : State X Y n, undoList d L (runState w L) = w := by
  induction L with
  | nil => intro w; rfl
  | cons a L ih =>
    intro w
    change (attemptMap a).symm (undoList d L (runState (attemptMap a w) L)) = w
    rw [ih, Equiv.symm_apply_apply]

/-- The state after the first `i` attempts is the pre-test state. -/
lemma runState_take (L : List (Attempt d.rules)) (w : State X Y n) (i : ℕ) :
    runState w (L.take i) = undoList d (L.drop i) (runState w L) := by
  have h : runState w L = runState (runState w (L.take i)) (L.drop i) := by
    unfold runState
    rw [← List.foldl_append, List.take_append_drop]
  rw [h, undoList_runState]

lemma state_ext {r r' : State X Y n} (h : ∀ z, joinState r z = joinState r' z) : r = r' :=
  Prod.ext (funext fun x => h (.inl x)) (funext fun y => h (.inr y))

end

omit [DecidableEq X] [DecidableEq Y]

variable {d} {C c₀ cPath : ℝ} {P : ℕ} (hd : RuleProperties d C P c₀ cPath)

include hd in
lemma moving_subset (j : J) : (d.rules j).moving ⊆ (d.rules j).patch :=
  (hd.locality j).1

include hd in
lemma map_off (j : J) (mark : (d.rules j).Mark) (r : State X Y n) (z : X ⊕ Y)
    (hz : d.blockOf z ∉ (d.rules j).moving) :
    joinState ((d.rules j).map mark r) z = joinState r z := by
  cases z with
  | inl x => exact (hd.locality j).2.1 r mark x hz
  | inr y => exact (hd.locality j).2.2.1 r mark y hz

include hd in
lemma agree_patch (j : J) {r r' : State X Y n} (h : d.Agree (d.rules j).patch r r') :
    (d.rules j).pass r = (d.rules j).pass r' ∧
      (∀ mark, (d.rules j).fail (r, mark) = (d.rules j).fail (r', mark)) ∧
      ∀ mark z, d.blockOf z ∈ (d.rules j).moving →
        joinState ((d.rules j).map mark r) z = joinState ((d.rules j).map mark r') z := by
  obtain ⟨h1, h2, h3, h4⟩ := (hd.locality j).2.2.2 r r' (fun x hx => h (.inl x) hx)
    (fun y hy => h (.inr y) hy)
  refine ⟨h1, h2, fun mark z hz => ?_⟩
  cases z with
  | inl x => exact h3 mark x hz
  | inr y => exact h4 mark y hz

include hd in
lemma symm_off (j : J) (mark : (d.rules j).Mark) (r : State X Y n) (z : X ⊕ Y)
    (hz : d.blockOf z ∉ (d.rules j).moving) :
    joinState (((d.rules j).map mark).symm r) z = joinState r z := by
  have h := map_off hd j mark (((d.rules j).map mark).symm r) z hz
  rwa [Equiv.apply_symm_apply, eq_comm] at h

include hd in
/-- The inverse move also reads only the patch. -/
lemma symm_agree_patch (j : J) (mark : (d.rules j).Mark) {r r' : State X Y n}
    (h : d.Agree (d.rules j).patch r r') :
    d.Agree (d.rules j).patch (((d.rules j).map mark).symm r)
      (((d.rules j).map mark).symm r') := by
  set s := ((d.rules j).map mark).symm r with hs
  set s' := ((d.rules j).map mark).symm r' with hs'
  set t : State X Y n := splitState fun z =>
    if d.blockOf z ∈ (d.rules j).patch then joinState s' z else joinState s z with ht
  have hjoin : ∀ z, joinState t z =
      if d.blockOf z ∈ (d.rules j).patch then joinState s' z else joinState s z := by
    intro z
    cases z <;> rfl
  have hts : d.Agree (d.rules j).patch t s' := fun z hz => by
    rw [hjoin, ite_eq_left hz]
  have hmap : (d.rules j).map mark t = r := by
    refine state_ext fun z => ?_
    by_cases hz : d.blockOf z ∈ (d.rules j).moving
    · have hzp := moving_subset hd j hz
      rw [(agree_patch hd j hts).2.2 mark z hz, hs', Equiv.apply_symm_apply]
      exact (h z hzp).symm
    · rw [map_off hd j mark t z hz, hjoin]
      split
      · rename_i hzp
        rw [hs', symm_off hd j mark r' z hz]
        exact (h z hzp).symm
      · rw [hs, symm_off hd j mark r z hz]
  have he : t = s := by rw [hs, ← hmap, Equiv.symm_apply_apply]
  intro z hz
  rw [← he]
  exact hts z hz

include hd in
lemma symm_agree (j : J) (mark : (d.rules j).Mark) {A : Finset (Site R R)}
    (hA : (d.rules j).patch ⊆ A) {r r' : State X Y n} (h : d.Agree A r r') :
    d.Agree A (((d.rules j).map mark).symm r) (((d.rules j).map mark).symm r') := by
  intro z hz
  by_cases hp : d.blockOf z ∈ (d.rules j).patch
  · exact symm_agree_patch hd j mark (fun w hw => h w (hA hw)) z hp
  · have hm : d.blockOf z ∉ (d.rules j).moving := fun hm => hp (moving_subset hd j hm)
    rw [symm_off hd j mark r z hm, symm_off hd j mark r' z hm]
    exact h z hz

include hd in
/-- Attempts outside a region can be dropped when undoing a run there. -/
lemma undoList_agree (A : Finset (Site R R)) (q : Attempt d.rules → Bool)
    (L : List (Attempt d.rules))
    (hin : ∀ a ∈ L, q a = true → a.2.isSome = true → (d.rules a.1).patch ⊆ A)
    (hout : ∀ a ∈ L, q a = false → a.2.isSome = true → Disjoint (d.rules a.1).moving A)
    (r : State X Y n) : d.Agree A (undoList d L r) (undoList d (L.filter q) r) := by
  induction L with
  | nil => intro z _; rfl
  | cons a L ih =>
    have ih' := ih (fun b hb => hin b (List.mem_cons_of_mem _ hb))
      (fun b hb => hout b (List.mem_cons_of_mem _ hb))
    obtain ⟨j, m⟩ := a
    cases hq : q ⟨j, m⟩
    · rw [List.filter_cons_of_neg (by simp [hq])]
      cases m with
      | none => exact ih'
      | some mark =>
        intro z hz
        have hm : d.blockOf z ∉ (d.rules j).moving := fun h =>
          Finset.disjoint_left.mp (hout _ List.mem_cons_self hq rfl) h hz
        exact (symm_off hd j mark _ z hm).trans (ih' z hz)
    · rw [List.filter_cons_of_pos (by simp [hq])]
      cases m with
      | none => exact ih'
      | some mark => exact symm_agree hd j mark (hin _ List.mem_cons_self hq rfl) ih'

end

end SigmaModel.HistoryJointLaw
