module

public import SigmaModel.Defs.Hist.Deletion

/-!
# Locality of the inverse maps of attempts (for `HistoryBirthRates`, P2:L2042–2053)

Inverse marked maps change only their moving sites, preserve agreement on sets containing
the patch, and commute when the moving sets miss the other patches.
-/

public section

namespace SigmaModel.HistoryBirthRates

open Hist Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem agree_iff {A : Finset (Site R R)} {r r' : State X Y n} :
    d.Agree A r r' ↔ (∀ x, d.block x ∈ A → r.1 x = r'.1 x) ∧
      ∀ y, d.obsBlock y ∈ A → r.2 y = r'.2 y :=
  ⟨fun h => ⟨fun x hx => h (.inl x) hx, fun y hy => h (.inr y) hy⟩,
    fun h z hz => by
      rcases z with x | y
      · exact h.1 x hz
      · exact h.2 y hz⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem agree_mono {A B : Finset (Site R R)} {r r' : State X Y n} (hAB : A ⊆ B)
    (h : d.Agree B r r') : d.Agree A r r' := fun z hz => h z (hAB hz)

section rule

variable {j : J} (hj : (d.rules j).Local)
include hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem map_outside (mark : (d.rules j).Mark) (r : State X Y n) (z : X ⊕ Y)
    (hz : d.blockOf z ∉ (d.rules j).moving) :
    joinState ((d.rules j).map mark r) z = joinState r z := by
  rcases z with x | y
  · exact hj.2.1 r mark x hz
  · exact hj.2.2.1 r mark y hz

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem symm_outside (mark : (d.rules j).Mark) (r : State X Y n) (z : X ⊕ Y)
    (hz : d.blockOf z ∉ (d.rules j).moving) :
    joinState (((d.rules j).map mark).symm r) z = joinState r z := by
  have h := map_outside hj mark (((d.rules j).map mark).symm r) z hz
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem pass_fail_eq {r r' : State X Y n} (h : d.Agree (d.rules j).patch r r') :
    (d.rules j).pass r = (d.rules j).pass r' ∧
      ∀ mark, (d.rules j).fail (r, mark) = (d.rules j).fail (r', mark) := by
  have h' := hj.2.2.2 r r' (agree_iff.mp h).1 (agree_iff.mp h).2
  exact ⟨h'.1, h'.2.1⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem map_moving (mark : (d.rules j).Mark) {r r' : State X Y n}
    (h : d.Agree (d.rules j).patch r r') (z : X ⊕ Y)
    (hz : d.blockOf z ∈ (d.rules j).moving) :
    joinState ((d.rules j).map mark r) z = joinState ((d.rules j).map mark r') z := by
  have h' := hj.2.2.2 r r' (agree_iff.mp h).1 (agree_iff.mp h).2
  rcases z with x | y
  · exact h'.2.2.1 mark x hz
  · exact h'.2.2.2 mark y hz

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem symm_agree (mark : (d.rules j).Mark) {A : Finset (Site R R)}
    (hA : (d.rules j).patch ⊆ A) {r r' : State X Y n} (h : d.Agree A r r') :
    d.Agree A (((d.rules j).map mark).symm r) (((d.rules j).map mark).symm r') := by
  classical
  set s := ((d.rules j).map mark).symm r with hs
  set s' := ((d.rules j).map mark).symm r' with hs'
  have hr : (d.rules j).map mark s = r := by simp [hs]
  have hr' : (d.rules j).map mark s' = r' := by simp [hs']
  -- glue `s` on the patch to `s'` outside it, and check that it is sent to `r'`
  let t : State X Y n := (fun x => if d.block x ∈ (d.rules j).patch then s.1 x else s'.1 x,
    fun y => if d.obsBlock y ∈ (d.rules j).patch then s.2 y else s'.2 y)
  have hts : d.Agree (d.rules j).patch t s :=
    agree_iff.mpr ⟨fun x hx => ite_eq_left hx, fun y hy => ite_eq_left hy⟩
  have htz : ∀ z, joinState t z =
      if d.blockOf z ∈ (d.rules j).patch then joinState s z else joinState s' z := by
    rintro (x | y) <;> rfl
  have ht : (d.rules j).map mark t = r' := by
    have key : ∀ z, joinState ((d.rules j).map mark t) z = joinState r' z := by
      intro z
      by_cases hm : d.blockOf z ∈ (d.rules j).moving
      · rw [map_moving hj mark hts z hm, hr]
        exact h z (hA (hj.1 hm))
      · rw [map_outside hj mark t z hm, htz]
        split
        · rename_i hp
          rw [← map_outside hj mark s z hm, hr]
          exact h z (hA hp)
        · rw [← map_outside hj mark s' z hm, hr']
    exact Prod.ext (funext fun x => key (.inl x)) (funext fun y => key (.inr y))
  have hts' : t = s' := by rw [hs', ← ht, Equiv.symm_apply_apply]
  intro z hz
  by_cases hp : d.blockOf z ∈ (d.rules j).patch
  · rw [← hts', htz, ite_eq_left hp]
  · have hm : d.blockOf z ∉ (d.rules j).moving := fun hm => hp (hj.1 hm)
    rw [hs, hs', symm_outside hj mark r z hm, symm_outside hj mark r' z hm]
    exact h z hz

end rule

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem map_comm {j k : J} (hj : (d.rules j).Local) (hk : (d.rules k).Local)
    (hjk : Disjoint (d.rules j).moving (d.rules k).patch)
    (hkj : Disjoint (d.rules k).moving (d.rules j).patch)
    (m : (d.rules j).Mark) (m' : (d.rules k).Mark) (r : State X Y n) :
    (d.rules j).map m ((d.rules k).map m' r) = (d.rules k).map m' ((d.rules j).map m r) := by
  have hBj : d.Agree (d.rules j).patch ((d.rules k).map m' r) r := fun z hz =>
    map_outside hk m' r z fun h => Finset.disjoint_left.mp hkj h hz
  have hAk : d.Agree (d.rules k).patch ((d.rules j).map m r) r := fun z hz =>
    map_outside hj m r z fun h => Finset.disjoint_left.mp hjk h hz
  have key : ∀ z, joinState ((d.rules j).map m ((d.rules k).map m' r)) z =
      joinState ((d.rules k).map m' ((d.rules j).map m r)) z := by
    intro z
    by_cases h1 : d.blockOf z ∈ (d.rules j).moving
    · have h2 : d.blockOf z ∉ (d.rules k).moving := fun h2 =>
        Finset.disjoint_left.mp hkj h2 (hj.1 h1)
      rw [map_outside hk m' _ z h2]
      exact map_moving hj m hBj z h1
    · rw [map_outside hj m _ z h1]
      by_cases h2 : d.blockOf z ∈ (d.rules k).moving
      · exact (map_moving hk m' hAk z h2).symm
      · rw [map_outside hk m' _ z h2, map_outside hk m' _ z h2, map_outside hj m _ z h1]
  exact Prod.ext (funext fun x => key (.inl x)) (funext fun y => key (.inr y))

/-! ### Words of inverse attempts -/

variable (hl : ∀ j, (d.rules j).Local)
include hl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem back_outside (F : Finset J) (l : List (Attempt d.rules))
    (hF : ∀ a ∈ l, a.2.isSome = true → a.1 ∈ F) (r : State X Y n) (z : X ⊕ Y)
    (hz : ∀ j ∈ F, d.blockOf z ∉ (d.rules j).moving) :
    joinState (l.foldl (fun w a => (attemptMap a).symm w) r) z = joinState r z := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih (fun b hb => hF b (List.mem_cons_of_mem a hb))]
    obtain ⟨j, o⟩ := a
    cases o with
    | none => rfl
    | some m => exact symm_outside (hl j) m r z (hz j (hF _ List.mem_cons_self rfl))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem back_agree (F : Finset J) (l : List (Attempt d.rules))
    (hF : ∀ a ∈ l, a.2.isSome = true → a.1 ∈ F) (A : Finset (Site R R))
    (hA : ∀ j ∈ F, (d.rules j).patch ⊆ A) {r r' : State X Y n} (h : d.Agree A r r') :
    d.Agree A (l.foldl (fun w a => (attemptMap a).symm w) r)
      (l.foldl (fun w a => (attemptMap a).symm w) r') := by
  induction l generalizing r r' with
  | nil => exact h
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    refine ih (fun b hb => hF b (List.mem_cons_of_mem a hb)) ?_
    obtain ⟨j, o⟩ := a
    cases o with
    | none => exact h
    | some m => exact symm_agree (hl j) m (hA j (hF _ List.mem_cons_self rfl)) h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem attempt_comm (a b : Attempt d.rules)
    (h : a.2.isSome = true → b.2.isSome = true →
      Disjoint (d.rules a.1).moving (d.rules b.1).patch ∧
      Disjoint (d.rules b.1).moving (d.rules a.1).patch) (r : State X Y n) :
    (attemptMap a).symm ((attemptMap b).symm r) =
      (attemptMap b).symm ((attemptMap a).symm r) := by
  obtain ⟨j, o⟩ := a
  obtain ⟨k, o'⟩ := b
  cases o with
  | none => rfl
  | some m =>
    cases o' with
    | none => rfl
    | some m' =>
      have hd := h rfl rfl
      change ((d.rules j).map m).symm (((d.rules k).map m').symm r) =
        ((d.rules k).map m').symm (((d.rules j).map m).symm r)
      apply ((d.rules j).map m).injective
      apply ((d.rules k).map m').injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← map_comm (hl j) (hl k) hd.1 hd.2 m m', Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem back_comm (l l' : List (Attempt d.rules))
    (h : ∀ a ∈ l, ∀ b ∈ l', a.2.isSome = true → b.2.isSome = true →
      Disjoint (d.rules a.1).moving (d.rules b.1).patch ∧
      Disjoint (d.rules b.1).moving (d.rules a.1).patch) (r : State X Y n) :
    l.foldl (fun w a => (attemptMap a).symm w)
        (l'.foldl (fun w a => (attemptMap a).symm w) r) =
      l'.foldl (fun w a => (attemptMap a).symm w)
        (l.foldl (fun w a => (attemptMap a).symm w) r) := by
  have one : ∀ a : Attempt d.rules,
      (∀ b ∈ l', a.2.isSome = true → b.2.isSome = true →
        Disjoint (d.rules a.1).moving (d.rules b.1).patch ∧
        Disjoint (d.rules b.1).moving (d.rules a.1).patch) → ∀ w : State X Y n,
      (attemptMap a).symm (l'.foldl (fun w a => (attemptMap a).symm w) w) =
        l'.foldl (fun w a => (attemptMap a).symm w) ((attemptMap a).symm w) := by
    intro a
    clear h
    induction l' with
    | nil => intro _ w; rfl
    | cons b m ih =>
      intro hm w
      rw [List.foldl_cons, List.foldl_cons, ih fun c hc => hm c (List.mem_cons_of_mem b hc),
        attempt_comm hl a b (hm b List.mem_cons_self)]
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons, one a (h a List.mem_cons_self)]
    exact ih (fun b hb => h b (List.mem_cons_of_mem a hb)) _

end SigmaModel.HistoryBirthRates
