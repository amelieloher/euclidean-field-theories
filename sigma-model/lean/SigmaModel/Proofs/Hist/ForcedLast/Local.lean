module

public import SigmaModel.Defs.Hist.Omissions
public import SigmaModel.Proofs.Hist.ForcedLast.Shapes

/-!
# Locality of attempt words, for `HistoryForcedLast.Stmt`
(P2:L1787–1800, L1839–1864, L1883–1890).

Inverse words preserve agreement on patches, and Jacobians, non-last densities
and cutoffs of a word factor over pairwise disjoint closed sets of labels.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryForcedLast

noncomputable section

set_option linter.unusedSectionVars false

/-! ### Products along the suffixes of a list -/

/-- The product of a term of each letter and the letters after it. -/
def suffixProd {α M : Type*} [CommMonoid M] (T : α → List α → M) : List α → M
  | [] => 1
  | a :: w => T a w * suffixProd T w

theorem prod_eq_suffixProd {α M : Type*} [CommMonoid M] (T : α → List α → M) {m : ℕ}
    (f : Fin m → α) :
    ∏ i : Fin m, T (f i) ((List.ofFn f).drop (i.val + 1)) = suffixProd T (List.ofFn f) := by
  induction m with
  | zero => simp [suffixProd]
  | succ m ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ, suffixProd, ← ih fun i => f i.succ]
    rfl

theorem suffixProd_nonneg {α : Type*} (T : α → List α → ℝ) (h : ∀ a w, 0 ≤ T a w)
    (w : List α) : 0 ≤ suffixProd T w := by
  induction w with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (h _ _) ih

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-! ### Inverse words -/

/-- The state before the word `w`, read from the state after it. -/
def undoL (w : List (Attempt d.rules)) (r : State X Y n) : State X Y n :=
  w.reverse.foldl (fun z a => (attemptMap a).symm z) r

theorem undoL_nil (r : State X Y n) : undoL (d := d) [] r = r := rfl

theorem undoL_cons (a : Attempt d.rules) (w : List (Attempt d.rules)) (r : State X Y n) :
    undoL (a :: w) r = (attemptMap a).symm (undoL w r) := by
  simp [undoL, List.foldl_append]

theorem runState_cons (a : Attempt d.rules) (w : List (Attempt d.rules)) (r : State X Y n) :
    runState r (a :: w) = runState (attemptMap a r) w := rfl

theorem runState_undoL (w : List (Attempt d.rules)) (r : State X Y n) :
    runState (undoL w r) w = r := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [runState_cons, undoL_cons, Equiv.apply_symm_apply]
    exact ih

theorem undoL_runState (w : List (Attempt d.rules)) (r : State X Y n) :
    undoL w (runState r w) = r := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    rw [runState_cons, undoL_cons, ih, Equiv.symm_apply_apply]

theorem runState_take_undoL (w : List (Attempt d.rules)) (r : State X Y n) (i : ℕ) :
    runState (undoL w r) (w.take i) = undoL (w.drop i) r := by
  induction w generalizing i r with
  | nil => simp [undoL, runState]
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.take_succ_cons, runState_cons, undoL_cons, Equiv.apply_symm_apply,
        List.drop_succ_cons]
      exact ih r i

/-! ### Agreement on sets of blocks -/

theorem agree_iff (A : Finset (Site R R)) (r r' : State X Y n) :
    d.Agree A r r' ↔ (∀ x, d.block x ∈ A → r.1 x = r'.1 x) ∧
      ∀ y, d.obsBlock y ∈ A → r.2 y = r'.2 y := by
  constructor
  · exact fun h => ⟨fun x hx => h (.inl x) hx, fun y hy => h (.inr y) hy⟩
  · rintro h (x | y) hz
    · exact h.1 x hz
    · exact h.2 y hz

theorem agree_refl (A : Finset (Site R R)) (r : State X Y n) : d.Agree A r r :=
  fun _ _ => rfl

theorem agree_trans {A : Finset (Site R R)} {r s t : State X Y n} (h : d.Agree A r s)
    (h' : d.Agree A s t) : d.Agree A r t := fun z hz => (h z hz).trans (h' z hz)

theorem agree_mono {A B : Finset (Site R R)} (hAB : A ⊆ B) {r r' : State X Y n}
    (h : d.Agree B r r') : d.Agree A r r' := fun z hz => h z (hAB hz)

/-- The inverse of a local map preserves agreement on a set containing its patch. -/
theorem agree_symm {k : J} (hk : (d.rules k).Local) (mark : (d.rules k).Mark)
    {A : Finset (Site R R)} (hA : (d.rules k).patch ⊆ A) {r r' : State X Y n}
    (h : d.Agree A r r') :
    d.Agree A (((d.rules k).map mark).symm r) (((d.rules k).map mark).symm r') := by
  classical
  obtain ⟨hmp, hfine, hobs, hloc⟩ := hk
  set s := ((d.rules k).map mark).symm r with hs
  set s' := ((d.rules k).map mark).symm r' with hs'
  have hr : (d.rules k).map mark s = r := Equiv.apply_symm_apply _ _
  have hr' : (d.rules k).map mark s' = r' := Equiv.apply_symm_apply _ _
  rw [agree_iff] at h ⊢
  have h1 : ∀ x, d.block x ∉ (d.rules k).moving → s.1 x = r.1 x := fun x hx => by
    rw [← hr]
    exact (hfine s mark x hx).symm
  have h1' : ∀ x, d.block x ∉ (d.rules k).moving → s'.1 x = r'.1 x := fun x hx => by
    rw [← hr']
    exact (hfine s' mark x hx).symm
  have h2 : ∀ y, d.obsBlock y ∉ (d.rules k).moving → s.2 y = r.2 y := fun y hy => by
    rw [← hr]
    exact (hobs s mark y hy).symm
  have h2' : ∀ y, d.obsBlock y ∉ (d.rules k).moving → s'.2 y = r'.2 y := fun y hy => by
    rw [← hr']
    exact (hobs s' mark y hy).symm
  let t : State X Y n :=
    (fun x => if d.block x ∈ (d.rules k).patch then s.1 x else s'.1 x,
      fun y => if d.obsBlock y ∈ (d.rules k).patch then s.2 y else s'.2 y)
  have ht := hloc t s (fun x hx => by exact ite_eq_left hx) (fun y hy => by exact ite_eq_left hy)
  have key : (d.rules k).map mark t = (d.rules k).map mark s' := by
    refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · by_cases hx : d.block x ∈ (d.rules k).moving
      · rw [ht.2.2.1 mark x hx, hr, hr']
        exact h.1 x (hA (hmp hx))
      · rw [hfine t mark x hx, hfine s' mark x hx]
        change (if d.block x ∈ (d.rules k).patch then s.1 x else s'.1 x) = s'.1 x
        split
        · rename_i hp
          rw [h1 x hx, h1' x hx]
          exact h.1 x (hA hp)
        · rfl
    · by_cases hy : d.obsBlock y ∈ (d.rules k).moving
      · rw [ht.2.2.2 mark y hy, hr, hr']
        exact h.2 y (hA (hmp hy))
      · rw [hobs t mark y hy, hobs s' mark y hy]
        change (if d.obsBlock y ∈ (d.rules k).patch then s.2 y else s'.2 y) = s'.2 y
        split
        · rename_i hp
          rw [h2 y hy, h2' y hy]
          exact h.2 y (hA hp)
        · rfl
  have hts : t = s' := ((d.rules k).map mark).injective key
  constructor
  · intro x hx
    by_cases hp : d.block x ∈ (d.rules k).patch
    · rw [← hts]
      exact (ite_eq_left hp).symm
    · have hm : d.block x ∉ (d.rules k).moving := fun m => hp (hmp m)
      rw [h1 x hm, h1' x hm]
      exact h.1 x hx
  · intro y hy
    by_cases hp : d.obsBlock y ∈ (d.rules k).patch
    · rw [← hts]
      exact (ite_eq_left hp).symm
    · have hm : d.obsBlock y ∉ (d.rules k).moving := fun m => hp (hmp m)
      rw [h2 y hm, h2' y hm]
      exact h.2 y hy

/-- A map moving nothing in a set does not change it. -/
theorem agree_symm_disjoint {k : J} (hk : (d.rules k).Local) (mark : (d.rules k).Mark)
    {A : Finset (Site R R)} (hA : Disjoint (d.rules k).moving A) (r : State X Y n) :
    d.Agree A (((d.rules k).map mark).symm r) r := by
  obtain ⟨_, hfine, hobs, _⟩ := hk
  set s := ((d.rules k).map mark).symm r with hs
  have hr : (d.rules k).map mark s = r := Equiv.apply_symm_apply _ _
  rw [agree_iff]
  constructor
  · intro x hx
    rw [← hr]
    exact (hfine s mark x (Finset.disjoint_right.1 hA hx)).symm
  · intro y hy
    rw [← hr]
    exact (hobs s mark y (Finset.disjoint_right.1 hA hy)).symm

/-- Only the letters of `D` are seen on `A`. -/
theorem agree_undoL_filter (hloc : ∀ j, (d.rules j).Local) (D : Finset J)
    (A : Finset (Site R R)) (w : List (Attempt d.rules))
    (hD : ∀ a ∈ w, a.1 ∈ D → (d.rules a.1).patch ⊆ A)
    (hN : ∀ a ∈ w, a.1 ∉ D → a.2.isSome = true → Disjoint (d.rules a.1).moving A)
    (r : State X Y n) :
    d.Agree A (undoL w r) (undoL (w.filter fun a => decide (a.1 ∈ D)) r) := by
  induction w with
  | nil => exact agree_refl _ _
  | cons a w ih =>
    have ih := ih (fun b hb => hD b (List.mem_cons_of_mem _ hb))
      (fun b hb => hN b (List.mem_cons_of_mem _ hb))
    by_cases ha : a.1 ∈ D
    · rw [List.filter_cons_of_pos (by simpa using ha), undoL_cons, undoL_cons]
      have hp := hD a List.mem_cons_self ha
      obtain ⟨k, m⟩ := a
      cases m with
      | none => exact ih
      | some mark => exact agree_symm (hloc k) mark hp ih
    · rw [List.filter_cons_of_neg (by simpa using ha), undoL_cons]
      have hm := hN a List.mem_cons_self ha
      obtain ⟨k, m⟩ := a
      cases m with
      | none => exact ih
      | some mark => exact agree_trans (agree_symm_disjoint (hloc k) mark (hm rfl) _) ih

/-! ### Factors of a word -/

/-- The area Jacobian of one letter, at the state after its inverse. -/
def jacOf (a : Attempt d.rules) (s : State X Y n) : ℝ :=
  match a.2 with
  | none => 1
  | some mark => d.invJac a.1 mark s

/-- The sampling density of one letter, at the state before it. -/
def densOf (a : Attempt d.rules) (s : State X Y n) : ℝ :=
  match a.2 with
  | none => (d.rules a.1).pass s
  | some mark => (d.rules a.1).fail (s, mark)

def jacL (w : List (Attempt d.rules)) (r : State X Y n) : ℝ :=
  suffixProd (fun a w => jacOf a (undoL w r)) w

/-- The densities of all attempts which are not the last one of their label. -/
def bareL (w : List (Attempt d.rules)) (r : State X Y n) : ℝ :=
  suffixProd (fun a w => if a.1 ∈ w.map Sigma.fst then densOf a (undoL (a :: w) r) else 1) w

/-- The cutoffs of the sites touching a moving set of the word. -/
def cutL (w : List (Attempt d.rules)) (r : State X Y n) : ℝ :=
  ∏ z ∈ Finset.univ.filter fun z => ∃ a ∈ w, a.2.isSome = true ∧
    (d.cutoffPatch z ∩ (d.rules a.1).moving).Nonempty, d.cutoff z (undoL w r)

/-- The patches of the labels in a set. -/
def patches (D : Finset J) : Finset (Site R R) := D.biUnion fun k => (d.rules k).patch

/-- Pairwise disjoint sets of labels which contain the neighbourhoods of all
failures of the word, and labels outside them attempted once. -/
structure Separated (D : J → Finset J) (w : List (Attempt d.rules)) : Prop where
  disj : Pairwise (Function.onFun Disjoint D)
  fail : ∀ a ∈ w, a.2.isSome = true → ∃ j, neighbours d.rules a.1 ⊆ D j
  free : w.Pairwise fun a b => (∀ j, a.1 ∉ D j) → b.1 ≠ a.1

variable {D : J → Finset J} {a : Attempt d.rules} {w : List (Attempt d.rules)}

theorem Separated.tail (h : Separated D (a :: w)) : Separated D w :=
  ⟨h.disj, fun b hb => h.fail b (List.mem_cons_of_mem _ hb), (List.pairwise_cons.1 h.free).2⟩

theorem moving_disjoint_patches (hloc : ∀ j, (d.rules j).Local) {D E : Finset J}
    (hDE : Disjoint D E) {k : J} (hk : neighbours d.rules k ⊆ D) :
    Disjoint (d.rules k).moving (patches (d := d) E) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.1 hx'
  have : l ∈ neighbours d.rules k := by
    refine (mem_neighbours k l).2 (Or.inr ?_)
    exact Finset.ne_empty_of_mem (Finset.mem_inter.2 ⟨(hloc k).1 hx, hxl⟩)
  exact Finset.disjoint_left.1 hDE (hk this) hl

theorem Separated.agree (hloc : ∀ j, (d.rules j).Local) (h : Separated D w) (j : J)
    (r : State X Y n) :
    d.Agree (patches (d := d) (D j)) (undoL w r)
      (undoL (w.filter fun a => decide (a.1 ∈ D j)) r) := by
  refine agree_undoL_filter hloc (D j) _ w (fun a _ ha => ?_) (fun a ha haD hf => ?_) r
  · exact Finset.subset_biUnion_of_mem (fun k => (d.rules k).patch) ha
  obtain ⟨i, hi⟩ := h.fail a ha hf
  have hij : i ≠ j := by
    rintro rfl
    exact haD (hi (self_mem_neighbours _))
  exact moving_disjoint_patches hloc (h.disj hij) hi

/-- A term which is local to the set of its label gives a product over the sets. -/
theorem suffixProd_separated (T : Attempt d.rules → List (Attempt d.rules) → ℝ)
    (hloc : ∀ j a w, Separated D (a :: w) → a.1 ∈ D j →
      T a w = T a (w.filter fun b => decide (b.1 ∈ D j)))
    (hfree : ∀ a w, Separated D (a :: w) → (∀ j, a.1 ∉ D j) → T a w = 1)
    (h : Separated D w) :
    suffixProd T w = ∏ j, suffixProd T (w.filter fun a => decide (a.1 ∈ D j)) := by
  induction w with
  | nil => simp [suffixProd]
  | cons a w ih =>
    rw [suffixProd, ih h.tail]
    by_cases ha : ∃ j, a.1 ∈ D j
    · obtain ⟨j, hj⟩ := ha
      have hne : ∀ i ∈ Finset.univ.erase j,
          suffixProd T ((a :: w).filter fun b => decide (b.1 ∈ D i)) =
            suffixProd T (w.filter fun b => decide (b.1 ∈ D i)) := by
        intro i hi
        rw [List.filter_cons_of_neg]
        have := Finset.disjoint_left.1 (h.disj (Finset.ne_of_mem_erase hi).symm) hj
        simpa using this
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => suffixProd T ((a :: w).filter fun b => decide (b.1 ∈ D i)))
          (Finset.mem_univ j),
        Finset.prod_congr rfl hne, List.filter_cons_of_pos (by simpa using hj), suffixProd,
        ← hloc j a w h hj, mul_assoc]
    · rw [not_exists] at ha
      rw [hfree a w h ha, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [List.filter_cons_of_neg (by simpa using ha i)]

theorem jacL_separated (hloc : ∀ j, (d.rules j).Local)
    (hjac : ∀ j mark r r', d.Agree (d.rules j).patch r r' →
      d.invJac j mark r = d.invJac j mark r')
    (h : Separated D w) (r : State X Y n) :
    jacL w r = ∏ j, jacL (w.filter fun a => decide (a.1 ∈ D j)) r := by
  refine suffixProd_separated _ (fun j a w hs ha => ?_) (fun a w hs ha => ?_) h
  · have hA := agree_mono (Finset.subset_biUnion_of_mem (fun k => (d.rules k).patch) ha)
      (hs.tail.agree hloc j r)
    obtain ⟨k, m⟩ := a
    cases m with
    | none => rfl
    | some mark => exact hjac k mark _ _ hA
  · obtain ⟨k, m⟩ := a
    cases m with
    | none => rfl
    | some mark =>
      obtain ⟨j, hj⟩ := hs.fail _ List.mem_cons_self rfl
      exact absurd (hj (self_mem_neighbours _)) (ha j)

theorem densOf_agree (hloc : ∀ j, (d.rules j).Local) (a : Attempt d.rules)
    {r r' : State X Y n} (h : d.Agree (d.rules a.1).patch r r') : densOf a r = densOf a r' := by
  rw [agree_iff] at h
  have := (hloc a.1).2.2.2 r r' h.1 h.2
  obtain ⟨k, m⟩ := a
  cases m with
  | none => exact this.1
  | some mark => exact this.2.1 mark

theorem bareL_separated (hloc : ∀ j, (d.rules j).Local) (h : Separated D w)
    (r : State X Y n) :
    bareL w r = ∏ j, bareL (w.filter fun a => decide (a.1 ∈ D j)) r := by
  refine suffixProd_separated _ (fun j a w hs ha => ?_) (fun a w hs ha => ?_) h
  · have hp := Finset.subset_biUnion_of_mem (fun k => (d.rules k).patch) ha
    have hA := hs.tail.agree hloc j r
    have hmem : a.1 ∈ w.map Sigma.fst ↔
        a.1 ∈ (w.filter fun b => decide (b.1 ∈ D j)).map Sigma.fst := by
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨b, hb, e⟩
        exact ⟨b, ⟨hb, e ▸ ha⟩, e⟩
      · rintro ⟨b, hb, e⟩
        exact ⟨b, hb.1, e⟩
    have hdens : densOf a (undoL (a :: w) r) =
        densOf a (undoL (a :: w.filter fun b => decide (b.1 ∈ D j)) r) := by
      refine densOf_agree hloc a (agree_mono hp ?_)
      rw [undoL_cons, undoL_cons]
      obtain ⟨k, m⟩ := a
      cases m with
      | none => exact hA
      | some mark => exact agree_symm (hloc k) mark hp hA
    rw [hdens]
    exact if_congr hmem rfl rfl
  · refine ite_eq_right fun hm => ?_
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact (List.pairwise_cons.1 hs.free).1 b hb ha e

theorem cutL_separated (hloc : ∀ j, (d.rules j).Local)
    (hpatch : ∀ z k, (d.cutoffPatch z ∩ (d.rules k).moving).Nonempty →
      d.cutoffPatch z ⊆ (d.rules k).patch)
    (hcut : ∀ z r r', d.Agree (d.cutoffPatch z) r r' → d.cutoff z r = d.cutoff z r')
    (h : Separated D w) (r : State X Y n) (hr : ∀ z, d.cutoff z r = 1) :
    ∏ z, d.cutoff z (undoL w r) = ∏ j, cutL (w.filter fun a => decide (a.1 ∈ D j)) r := by
  classical
  let Z : J → Finset (X ⊕ Y) := fun j => Finset.univ.filter fun z =>
    ∃ a ∈ w.filter (fun a => decide (a.1 ∈ D j)), a.2.isSome = true ∧
      (d.cutoffPatch z ∩ (d.rules a.1).moving).Nonempty
  have hZ : ∀ j z, z ∈ Z j → d.cutoffPatch z ⊆ patches (d := d) (D j) := by
    intro j z hz
    obtain ⟨_, a, ha, _, hne⟩ := Finset.mem_filter.1 hz
    have haD : a.1 ∈ D j := of_decide_eq_true (List.mem_filter.1 ha).2
    exact (hpatch z a.1 hne).trans
      (Finset.subset_biUnion_of_mem (fun k => (d.rules k).patch) haD)
  have hdisj : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint Z := by
    intro i _ j _ hij
    change Disjoint (Z i) (Z j)
    rw [Finset.disjoint_left]
    intro z hi hj
    obtain ⟨_, a, ha, hf, hne⟩ := Finset.mem_filter.1 hj
    have haD : a.1 ∈ D j := of_decide_eq_true (List.mem_filter.1 ha).2
    obtain ⟨l, hl⟩ := h.fail a (List.mem_of_mem_filter ha) hf
    obtain rfl : l = j := by
      by_contra hne'
      exact Finset.disjoint_left.1 (h.disj hne') (hl (self_mem_neighbours _)) haD
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.1 (moving_disjoint_patches hloc (h.disj hij.symm) hl) hx.2
      (hZ i z hi hx.1)
  have hin : ∀ j, ∀ z ∈ Z j, d.cutoff z (undoL w r) =
      d.cutoff z (undoL (w.filter fun a => decide (a.1 ∈ D j)) r) := fun j z hz =>
    hcut z _ _ (agree_mono (hZ j z hz) (h.agree hloc j r))
  have hout : ∀ z ∉ Finset.univ.biUnion Z, d.cutoff z (undoL w r) = 1 := by
    intro z hz
    have hA : d.Agree (d.cutoffPatch z) (undoL w r) r := by
      have := agree_undoL_filter hloc ∅ (d.cutoffPatch z) w
        (fun a _ ha => absurd ha (Finset.notMem_empty _)) (fun a ha _ hf => ?_) r
      · have e : (w.filter fun a => decide (a.1 ∈ (∅ : Finset J))) = [] := by
          rw [List.filter_eq_nil_iff]
          simp
        rw [e, undoL_nil] at this
        exact this
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, hj⟩ := h.fail a ha hf
      refine hz (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2
        ⟨Finset.mem_univ _, a, List.mem_filter.2 ⟨ha, ?_⟩, hf, x,
          Finset.mem_inter.2 ⟨hx', hx⟩⟩⟩)
      exact decide_eq_true (hj (self_mem_neighbours _))
    rw [hcut z _ _ hA]
    exact hr z
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.biUnion Z))
    (fun z _ hz => hout z hz), Finset.prod_biUnion hdisj]
  exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun z hz => hin j z hz

/-! ### Last attempts -/

/-- Every label next to a failure is attempted again. -/
def Retried : List (Attempt d.rules) → Prop
  | [] => True
  | a :: w => (a.2.isSome = true → ∀ k ∈ neighbours d.rules a.1, k ∈ w.map Sigma.fst) ∧
      Retried w

/-- The last attempt of a label is a success, read at the final state. -/
theorem last_success (hloc : ∀ j, (d.rules j).Local) (h : Retried (a :: w))
    (ha : a.1 ∉ w.map Sigma.fst) (r : State X Y n) :
    a.2 = none ∧ densOf a (undoL (a :: w) r) = (d.rules a.1).pass r := by
  have hnone : a.2 = none := by
    cases hm : a.2 with
    | none => rfl
    | some mark =>
      exact absurd (h.1 (by rw [hm]; rfl) a.1 (self_mem_neighbours _)) ha
  have hw : ∀ (w : List (Attempt d.rules)), Retried w → a.1 ∉ w.map Sigma.fst →
      d.Agree (d.rules a.1).patch (undoL w r) r := by
    intro w
    induction w with
    | nil => exact fun _ _ => agree_refl _ _
    | cons b w ih =>
      intro hb hn
      rw [List.map_cons, List.mem_cons, not_or] at hn
      have ih := ih hb.2 hn.2
      rw [undoL_cons]
      obtain ⟨k, m⟩ := b
      cases m with
      | none => exact ih
      | some mark =>
        refine agree_trans (agree_symm_disjoint (hloc k) mark ?_ _) ih
        rw [Finset.disjoint_left]
        intro x hx hx'
        refine hn.2 (hb.1 rfl a.1 ((mem_neighbours k a.1).2 (Or.inr ?_)))
        exact Finset.ne_empty_of_mem (Finset.mem_inter.2 ⟨(hloc k).1 hx, hx'⟩)
  refine ⟨hnone, ?_⟩
  obtain ⟨k, m⟩ := a
  obtain rfl : m = none := hnone
  have hA := hw w h.2 ha
  rw [agree_iff] at hA
  rw [undoL_cons]
  exact ((hloc k).2.2.2 _ _ hA.1 hA.2).1

/-- The product of the non-last densities and of `h` over the last attempts. -/
theorem suffixProd_last (h : J → ℝ) (r : State X Y n) (hw : Retried w) :
    suffixProd (fun a v => if a.1 ∈ v.map Sigma.fst then densOf a (undoL (a :: v) r)
      else h a.1) w = bareL w r * ∏ k ∈ (w.map Sigma.fst).toFinset, h k := by
  induction w with
  | nil => simp [suffixProd, bareL]
  | cons a w ih =>
    unfold bareL at ih ⊢
    rw [suffixProd, suffixProd, ih hw.2, List.map_cons, List.toFinset_cons]
    by_cases ha : a.1 ∈ w.map Sigma.fst
    · rw [ite_eq_left ha, ite_eq_left ha,
        Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
      ring
    · rw [ite_eq_right ha, ite_eq_right ha,
        Finset.prod_insert (fun k => ha (List.mem_toFinset.1 k))]
      ring

end

end SigmaModel.HistoryForcedLast
