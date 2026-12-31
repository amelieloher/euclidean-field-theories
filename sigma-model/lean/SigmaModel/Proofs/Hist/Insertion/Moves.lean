module

public import SigmaModel.Defs.Hist.Jets
public import SigmaModel.Proofs.Compact.Minimum.Chart
import SigmaModel.Proofs.Hist.Insertion.Affine

/-!
# `HistoryInsertionSmallness`: the composed inverse moves (P2:L2232–2235)

A list of inverse moves is read on the ambient space. Each move reads one block, so the block
of a site is moved only by the attempts whose moving set contains it. The derivatives through
order nine of the composition are bounded by a constant to the number of these attempts,
uniformly in the volume.
-/

public section

open Filter Set SigmaModel.Compact SigmaModel.Hist
open scoped Topology Nat

namespace SigmaModel.HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

/-- The inverse of a list of attempts, applied in the order of the list. -/
@[expose] def undoList (l : List (Attempt d.rules)) (r : State X Y n) : State X Y n :=
  l.foldl (fun z a => (attemptMap a).symm z) r

/-- The attempts of a collection in the order in which they are undone. -/
@[expose] def moves (η : d.Collection) : List (Attempt d.rules) :=
  (memberList η).flatMap fun g => g.attempts.reverse

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem undo_eq (η : d.Collection) (r : State X Y n) :
    Collection.undo η r = undoList d (moves d η) r := by
  unfold Collection.undo Word.undo undoList moves
  rw [List.foldl_flatMap]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem joinState_splitState (f : Config (X ⊕ Y) n) : joinState (splitState f) = f := by
  funext z
  cases z <;> rfl

/-- The attempts which change the block `o`. -/
@[expose] def keep (o : Site R R) (a : Attempt d.rules) : Bool :=
  a.2.isSome && decide (o ∈ (d.rules a.1).moving)

/-- Two states agree on the block `o`. -/
@[expose] def BlockAgree (o : Site R R) (r r' : State X Y n) : Prop :=
  ∀ z, d.blockOf z = o → joinState r z = joinState r' z

section States

variable {d}
variable (hblock : ∀ j, (d.rules j).BlockMaps) (hloc : ∀ j, (d.rules j).Local)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
include hblock in
theorem attempt_blockAgree (a : Attempt d.rules) {o : Site R R} {r r' : State X Y n}
    (h : BlockAgree d o r r') :
    BlockAgree d o ((attemptMap a).symm r) ((attemptMap a).symm r') := by
  obtain ⟨j, _ | mark⟩ := a
  · exact h
  · have hb := (hblock j mark).2 o r r' (fun x hx => h (Sum.inl x) hx)
      (fun y hy => h (Sum.inr y) hy)
    rintro (x | y) hz
    · exact hb.1 x hz
    · exact hb.2 y hz

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
include hloc in
theorem attempt_blockFixed (a : Attempt d.rules) {o : Site R R} (ha : keep d o a = false)
    (r : State X Y n) : BlockAgree d o ((attemptMap a).symm r) r := by
  obtain ⟨j, _ | mark⟩ := a
  · exact fun _ _ => rfl
  · have ho : o ∉ (d.rules j).moving := by simpa [keep] using ha
    have hr := ((d.rules j).map mark).apply_symm_apply r
    rintro (x | y) hz
    · have h := (hloc j).2.1 (((d.rules j).map mark).symm r) mark x
        (by rw [show d.block x = o from hz]; exact ho)
      rw [hr] at h
      exact h.symm
    · have h := (hloc j).2.2.1 (((d.rules j).map mark).symm r) mark y
        (by rw [show d.obsBlock y = o from hz]; exact ho)
      rw [hr] at h
      exact h.symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
include hblock hloc in
theorem undoList_filter (o : Site R R) (l : List (Attempt d.rules)) {r r' : State X Y n}
    (h : BlockAgree d o r r') :
    BlockAgree d o (undoList d l r) (undoList d (l.filter (keep d o)) r') := by
  induction l generalizing r r' with
  | nil => exact h
  | cons a l ih =>
      by_cases ha : keep d o a = true
      · rw [List.filter_cons_of_pos ha]
        exact ih (attempt_blockAgree hblock a h)
      · rw [List.filter_cons_of_neg ha]
        have ha' : keep d o a = false := by simpa using ha
        exact ih fun z hz => (attempt_blockFixed hloc a ha' r z hz).trans (h z hz)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem undoList_fine (l : List (Attempt d.rules)) {r r' : State X Y n} (h : r.1 = r'.1) :
    (undoList d l r).1 = (undoList d l r').1 := by
  induction l generalizing r r' with
  | nil => exact h
  | cons a l ih =>
      apply ih
      obtain ⟨j, _ | mark⟩ := a
      · exact h
      · exact congrArg ((d.rules j).fineMap mark).symm h

end States

/-! ### The ambient reading -/

/-- The configurations with all vectors nonzero. -/
@[expose] def nonzero (X Y : Type) (n : ℕ) : Set (X ⊕ Y → Amb n) :=
  ambientChart (Set.univ : Set (Config (X ⊕ Y) n))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem mem_nonzero {v : X ⊕ Y → Amb n} : v ∈ nonzero X Y n ↔ ∀ z, v z ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem isOpen_nonzero : IsOpen (nonzero X Y n) :=
  CompactMinimumTools.isOpen_ambientChart isOpen_univ

/-- The state of the directions of a nonzero ambient configuration. -/
@[expose] noncomputable def unitState (v : X ⊕ Y → Amb n) (hv : ∀ z, v z ≠ 0) :
    State X Y n :=
  splitState fun z => unitSpin (v z) (hv z)

/-- The ambient reading of a state map. -/
@[expose] noncomputable def amb (T : State X Y n → State X Y n) (v : X ⊕ Y → Amb n) :
    X ⊕ Y → Amb n :=
  fun z => normalizedExtension
    (fun q : Config (X ⊕ Y) n => (joinState (T (splitState q)) z : Amb n)) v

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem amb_apply (T : State X Y n → State X Y n) {v : X ⊕ Y → Amb n} (hv : ∀ z, v z ≠ 0) :
    amb T v = fun z => (joinState (T (unitState v hv)) z : Amb n) := by
  funext z
  rw [amb, normalizedExtension, dite_eq_left hv]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem amb_mem (T : State X Y n → State X Y n) {v : X ⊕ Y → Amb n}
    (hv : v ∈ nonzero X Y n) : amb T v ∈ nonzero X Y n := by
  rw [mem_nonzero] at hv ⊢
  intro z
  rw [amb_apply T hv]
  exact CompactMinimumTools.spin_ne_zero _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem unitState_of_coe {v : X ⊕ Y → Amb n} (hv : ∀ z, v z ≠ 0) (q : Config (X ⊕ Y) n)
    (h : v = fun z => (q z : Amb n)) : unitState v hv = splitState q := by
  subst h
  unfold unitState
  congr 1
  funext z
  exact Subtype.ext (CompactMinimumTools.hat_coe (q z))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem unitState_amb (T : State X Y n → State X Y n) {v : X ⊕ Y → Amb n}
    (hv : ∀ z, v z ≠ 0) (h : ∀ z, amb T v z ≠ 0) :
    unitState (amb T v) h = T (unitState v hv) :=
  unitState_of_coe h (joinState (T (unitState v hv))) (amb_apply T hv)

/-- The composition of the inverse moves of a list, read on the ambient space. -/
@[expose] noncomputable def comp :
    List (Attempt d.rules) → (X ⊕ Y → Amb n) → (X ⊕ Y → Amb n)
  | [] => id
  | a :: l => comp l ∘ amb (attemptMap a).symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem comp_mem (l : List (Attempt d.rules)) {v : X ⊕ Y → Amb n} (hv : v ∈ nonzero X Y n) :
    comp d l v ∈ nonzero X Y n := by
  induction l generalizing v with
  | nil => exact hv
  | cons a l ih => exact ih (amb_mem _ hv)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem comp_unit (l : List (Attempt d.rules)) {v : X ⊕ Y → Amb n} (hv : ∀ z, v z ≠ 0)
    (h : ∀ z, comp d l v z ≠ 0) :
    unitState (comp d l v) h = undoList d l (unitState v hv) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
      have ha := mem_nonzero.1 (amb_mem (attemptMap a).symm (mem_nonzero.2 hv))
      refine (ih ha h).trans ?_
      rw [unitState_amb _ hv ha]
      rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- On unit configurations the composition is the composed inverse, or the identity. -/
theorem comp_coe (l : List (Attempt d.rules)) (q : Config (X ⊕ Y) n) :
    ∃ q' : Config (X ⊕ Y) n, comp d l (fun z => (q z : Amb n)) = fun z => (q' z : Amb n) := by
  induction l generalizing q with
  | nil => exact ⟨q, rfl⟩
  | cons a l ih =>
      have hv : ∀ z, (q z : Amb n) ≠ 0 := fun z => CompactMinimumTools.spin_ne_zero _
      obtain ⟨q', h⟩ := ih (joinState ((attemptMap a).symm (unitState _ hv)))
      exact ⟨q', by rw [← h, comp, Function.comp_apply, amb_apply _ hv]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem comp_blockAgree (hblock : ∀ j, (d.rules j).BlockMaps) (l : List (Attempt d.rules))
    {o : Site R R} {v v' : X ⊕ Y → Amb n} (hv : v ∈ nonzero X Y n)
    (hv' : v' ∈ nonzero X Y n) (h : ∀ z, d.blockOf z = o → v z = v' z) :
    ∀ z, d.blockOf z = o → comp d l v z = comp d l v' z := by
  induction l generalizing v v' with
  | nil => exact h
  | cons a l ih =>
      refine ih (amb_mem _ hv) (amb_mem _ hv') fun z hz => ?_
      rw [amb_apply _ (mem_nonzero.1 hv), amb_apply _ (mem_nonzero.1 hv')]
      have hs : BlockAgree d o (unitState v (mem_nonzero.1 hv))
          (unitState v' (mem_nonzero.1 hv')) := fun w hw => by
        rw [unitState, unitState, joinState_splitState, joinState_splitState]
        congr 1
        exact h w hw
      exact congrArg Subtype.val (attempt_blockAgree hblock a hs z hz)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem comp_fine (l : List (Attempt d.rules))
    {v v' : X ⊕ Y → Amb n}
    (hv : v ∈ nonzero X Y n) (hv' : v' ∈ nonzero X Y n)
    (h : ∀ x, v (Sum.inl x) = v' (Sum.inl x)) :
    ∀ x, comp d l v (Sum.inl x) = comp d l v' (Sum.inl x) := by
  induction l generalizing v v' with
  | nil => exact h
  | cons a l ih =>
      refine ih (amb_mem _ hv) (amb_mem _ hv') fun x => ?_
      rw [amb_apply _ (mem_nonzero.1 hv), amb_apply _ (mem_nonzero.1 hv')]
      have hs : (unitState v (mem_nonzero.1 hv)).1 = (unitState v' (mem_nonzero.1 hv')).1 := by
        funext w
        change unitSpin (v (Sum.inl w)) (mem_nonzero.1 hv _) =
          unitSpin (v' (Sum.inl w)) (mem_nonzero.1 hv' _)
        congr 1
        exact h w
      have h1 := undoList_fine (d := d) [a] hs
      exact congrArg Subtype.val (congrFun h1 x)

end SigmaModel.HistoryInsertionSmallness
