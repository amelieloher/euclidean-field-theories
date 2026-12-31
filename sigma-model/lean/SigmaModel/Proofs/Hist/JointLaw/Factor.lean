module

public import SigmaModel.Proofs.Hist.JointLaw.Local
public import SigmaModel.Proofs.Hist.JointLaw.RunFacts

/-!
# p.cpt.history/joint, factorization of a run (P2:L1831–1836, L1839–1863)

The Jacobian, the attempt densities and the incoming cutoffs of a full run are
the product of the pass probabilities at the endpoint and of the local weights of
the restricted runs.
-/

@[expose] public section

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact

/-- A product over the positions splits along disjoint sets of labels. -/
lemma prod_positions {J : Type} {M : Type*} [Fintype J] [LinearOrder J] [CommMonoid M]
    {budget : ℕ}
    (s : Shape J budget) (S : J → Finset J) (hS : ∀ j k l, l ∈ S j → l ∈ S k → j = k)
    (f : Fin s.2.1.val → M) (hf : ∀ k, (∀ j, (s.2.2 k).1 ∉ S j) → f k = 1) :
    ∏ k, f k = ∏ j, ∏ i : Fin (cut s (S j)).2.1.val, f ((pos s (S j)).get i) := by
  classical
  let e : (Σ j, Fin (cut s (S j)).2.1.val) → Fin s.2.1.val :=
    fun a => (pos s (S a.1)).get a.2
  have he : Function.Injective e := by
    rintro ⟨j, i⟩ ⟨k, i'⟩ h
    have hj : (s.2.2 (e ⟨j, i⟩)).1 ∈ S j := (mem_pos s _ _).mp (List.get_mem _ _)
    have hk : (s.2.2 (e ⟨k, i'⟩)).1 ∈ S k := (mem_pos s _ _).mp (List.get_mem _ _)
    obtain rfl := hS j k _ hj (h ▸ hk)
    have hi : i = i' := (pos_nodup _ _).get_inj_iff.mp h
    subst hi
    rfl
  rw [← Fintype.prod_sigma' (fun j (i : Fin (cut s (S j)).2.1.val) =>
    f ((pos s (S j)).get i))]
  refine (Finset.prod_of_injOn e he.injOn (fun _ _ => Finset.mem_univ _) (fun k _ hk => ?_)
    fun a _ => rfl).symm
  refine hf k fun j h => hk ?_
  obtain ⟨i, hi⟩ := List.get_of_mem ((mem_pos s (S j) k).mpr h)
  exact ⟨⟨j, i⟩, Finset.mem_coe.mpr (Finset.mem_univ _), hi⟩

/-- Dropping in a filtered enumeration, for a named list. -/
lemma drop_filter_named {m : ℕ} (q : Fin m → Bool) (P : List (Fin m))
    (hP : P = (List.finRange m).filter q) (i : Fin P.length) :
    P.drop i.val = ((List.finRange m).drop (P.get i).val).filter q ∧
      P.drop (i.val + 1) = ((List.finRange m).drop ((P.get i).val + 1)).filter q := by
  obtain ⟨k, hk⟩ : ∃ k, P.get i = k := ⟨_, rfl⟩
  rw [hk]
  have hqk : q k = true := by
    have h : k ∈ (List.finRange m).filter q := hP ▸ hk ▸ List.get_mem P i
    exact (List.mem_filter.mp h).2
  have hkl : k.val < (List.finRange m).length := by simp
  have hdrop : (List.finRange m).drop k.val = k :: (List.finRange m).drop (k.val + 1) := by
    rw [List.drop_eq_getElem_cons hkl, List.getElem_finRange]
    rfl
  set A := ((List.finRange m).take k.val).filter q with hA
  set B := ((List.finRange m).drop (k.val + 1)).filter q with hB
  have hsplit : P = A ++ k :: B := by
    rw [hP, hA, hB]
    conv_lhs => rw [← List.take_append_drop k.val (List.finRange m), hdrop]
    rw [List.filter_append, List.filter_cons_of_pos hqk]
  have hnd : P.Nodup := hP ▸ (List.nodup_finRange m).filter q
  have hlen : A.length < P.length := by
    rw [hsplit, List.length_append, List.length_cons]
    omega
  have hget : P.get ⟨A.length, hlen⟩ = k := by
    rw [List.get_eq_getElem]
    simp only [hsplit]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  have hi : i.val = A.length := by
    have : (⟨A.length, hlen⟩ : Fin P.length) = i := hnd.get_inj_iff.mp (hget.trans hk.symm)
    exact (congrArg Fin.val this).symm
  constructor
  · rw [hi, hdrop, List.filter_cons_of_pos hqk, ← hB]
    conv_lhs => rw [hsplit]
    exact List.drop_left
  · rw [hi]
    conv_lhs => rw [hsplit, List.append_cons]
    have : (A ++ [k]).length = A.length + 1 := by simp
    rw [← this]
    exact List.drop_left

/-- Dropping in a filtered enumeration. -/
lemma drop_filter_finRange {m : ℕ} (q : Fin m → Bool)
    (i : Fin ((List.finRange m).filter q).length) :
    ((List.finRange m).filter q).drop i.val =
        ((List.finRange m).drop (((List.finRange m).filter q).get i).val).filter q ∧
      ((List.finRange m).filter q).drop (i.val + 1) =
        ((List.finRange m).drop ((((List.finRange m).filter q).get i).val + 1)).filter q :=
  drop_filter_named q _ rfl i

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
variable (d : StepData X Y (Site R R) J n)

/-- The density of one attempt at its pre-test state. -/
def density (a : Attempt d.rules) (r : State X Y n) : ℝ :=
  match a.2 with
  | none => (d.rules a.1).pass r
  | some mark => (d.rules a.1).fail (r, mark)

/-- The inverse area Jacobian of one attempt at its post-test state. -/
def jacFactor (a : Attempt d.rules) (r : State X Y n) : ℝ :=
  match a.2 with
  | none => 1
  | some mark => d.invJac a.1 mark r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma attemptDensity_eq (g : d.Word) (r : State X Y n) (i : Fin g.1.2.1.val) :
    d.attemptDensity g r i = density d (g.attempt i) (d.preTest g r i.val) := by
  unfold StepData.attemptDensity density
  split <;> split <;> simp_all

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
lemma jacobian_eq (g : d.Word) (r : State X Y n) :
    d.jacobian g r = ∏ i : Fin g.1.2.1.val,
      jacFactor d (g.attempt i) (d.preTest g r (i.val + 1)) := by
  unfold StepData.jacobian jacFactor
  refine Finset.prod_congr rfl fun i _ => ?_
  split <;> split <;> simp_all

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
lemma restrict_attempt (g : d.Word) (A : Finset J) (i : Fin (cut g.1 A).2.1.val) :
    (g.restrict A).attempt i = g.attempt ((pos g.1 A).get i) := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The attempts of a restricted word after a position. -/
lemma restrict_drop (g : d.Word) (A : Finset J) (i : Fin (cut g.1 A).2.1.val) :
    (g.restrict A).attempts.drop i.val =
        (g.attempts.drop ((pos g.1 A).get i).val).filter (fun a => a.1 ∈ A) ∧
      (g.restrict A).attempts.drop (i.val + 1) =
        (g.attempts.drop (((pos g.1 A).get i).val + 1)).filter (fun a => a.1 ∈ A) := by
  have h1 : (g.restrict A).attempts = (pos g.1 A).map g.attempt := by
    change List.ofFn (g.attempt ∘ (pos g.1 A).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  have h2 : g.attempts = (List.finRange g.1.2.1.val).map g.attempt := List.ofFn_eq_map
  have h := drop_filter_finRange (fun k => decide ((g.1.2.2 k).1 ∈ A)) i
  rw [h1, h2]
  simp only [← List.map_drop, List.filter_map]
  exact ⟨congrArg (List.map g.attempt) h.1, congrArg (List.map g.attempt) h.2⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
lemma restrict_attempts (g : d.Word) (A : Finset J) :
    (g.restrict A).attempts = g.attempts.filter (fun a => a.1 ∈ A) := by
  have h1 : (g.restrict A).attempts = (pos g.1 A).map g.attempt := by
    change List.ofFn (g.attempt ∘ (pos g.1 A).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [h1, show g.attempts = (List.finRange g.1.2.1.val).map g.attempt from List.ofFn_eq_map,
    List.filter_map]
  rfl

/-! ### A full run and its components -/

/-- A run of the pending rule on all labels. -/
structure FullRun (o : Out J d.budget)
    (x : (↥(Finset.univ : Finset J) → ℝ) × Marks d.rules ((Finset.univ, o) : Shape J d.budget)) :
    Prop where
  marks : ∀ i, (x.2 i).isRight = (o.2 i).2
  good : Good d.rules (Word.priority (rules := d.rules) (budget := d.budget)
    ⟨(Finset.univ, o), x⟩) Finset.univ Finset.univ (outList o)

/-- The word with shape all labels. -/
abbrev fullWord (o : Out J d.budget)
    (x : (↥(Finset.univ : Finset J) → ℝ) × Marks d.rules ((Finset.univ, o) : Shape J d.budget)) :
    d.Word := ⟨(Finset.univ, o), x⟩

/-- The failing labels of an outcome word. -/
abbrev failing (o : Out J d.budget) : Finset J :=
  Shape.failures (J := J) (budget := d.budget) (Finset.univ, o)

/-- The closed neighbourhood of the component in the slot `j`. -/
abbrev region (o : Out J d.budget) (j : J) : Finset J := owned d.rules (failing d o) j

/-- The patches of a set of labels. -/
abbrev sites (S : Finset J) : Finset (Site R R) := S.biUnion fun l => (d.rules l).patch

variable {d} {C c₀ cPath : ℝ} {P : ℕ} (hd : RuleProperties d C P c₀ cPath)
variable {o : Out J d.budget}
  {x : (↥(Finset.univ : Finset J) → ℝ) × Marks d.rules ((Finset.univ, o) : Shape J d.budget)}
  (hx : FullRun d o x)

include hx in
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma attempt_outcome (i : Fin o.1.val) :
    ((fullWord d o x).attempt i).2.isSome = (o.2 i).2 := by
  rw [← hx.marks i]
  change (x.2 i).getRight?.isSome = _
  cases x.2 i <;> rfl

include hx in
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma failing_of_attempt (a : Attempt d.rules) (ha : a ∈ (fullWord d o x).attempts)
    (hs : a.2.isSome = true) : a.1 ∈ failing d o := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  rw [mem_shape_failures]
  refine List.mem_ofFn.mpr ⟨i, Prod.ext rfl ?_⟩
  exact (attempt_outcome hx i).symm.trans hs

include hd in
omit [DecidableEq X] [DecidableEq Y] in
/-- A failing label outside the region moves nothing in its patches. -/
lemma far_moving (j a : J) (ha : a ∈ failing d o) (hn : a ∉ region d o j) :
    Disjoint (d.rules a).moving (sites d (region d o j)) := by
  rw [Finset.disjoint_left]
  intro z hz hs
  obtain ⟨l, hl, hzl⟩ := Finset.mem_biUnion.mp hs
  have hla : l ∈ neighbours d.rules a := by
    refine (mem_neighbours _ _ _).mpr (Or.inr ?_)
    exact Finset.ne_empty_of_mem (Finset.mem_inter.mpr ⟨moving_subset hd a hz, hzl⟩)
  have h := owned_near d.rules ha hla hl
  obtain ⟨hc, -⟩ := mem_owned d.rules hl
  exact hn (neighbours_subset_owned d.rules hc h (self_mem_neighbours d.rules a))

include hd hx in
omit [DecidableEq X] [DecidableEq Y] in
/-- Undoing the whole run or the restricted run agrees on the region. -/
lemma undo_agree (j : J) (k : ℕ) (r : State X Y n) :
    d.Agree (sites d (region d o j))
      (undoList d ((fullWord d o x).attempts.drop k) r)
      (undoList d (((fullWord d o x).attempts.drop k).filter
        (fun a => a.1 ∈ region d o j)) r) := by
  refine undoList_agree hd _ _ _ (fun a _ h _ => ?_) (fun a ha h hs => ?_) r
  · exact Finset.subset_biUnion_of_mem (fun l => (d.rules l).patch) (of_decide_eq_true h)
  · exact far_moving hd j a.1 (failing_of_attempt hx a (List.mem_of_mem_drop ha) hs)
      (of_decide_eq_false h)

/-- The restricted word of the slot `j`. -/
abbrev part (o : Out J d.budget)
    (x : (↥(Finset.univ : Finset J) → ℝ) × Marks d.rules ((Finset.univ, o) : Shape J d.budget))
    (j : J) : d.Word := (fullWord d o x).restrict (region d o j)

/-- The position in the full word of a position of a part. -/
abbrev place (o : Out J d.budget) (j : J)
    (i : Fin (cut ((Finset.univ, o) : Shape J d.budget) (region d o j)).2.1.val) : Fin o.1.val :=
  (pos ((Finset.univ, o) : Shape J d.budget) (region d o j)).get i

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma place_label (j : J)
    (i : Fin (cut ((Finset.univ, o) : Shape J d.budget) (region d o j)).2.1.val) :
    (o.2 (place o j i)).1 ∈ region d o j :=
  (mem_pos ((Finset.univ, o) : Shape J d.budget) _ _).mp (List.get_mem _ _)

include hd hx in
omit [DecidableEq X] [DecidableEq Y] in
lemma preTest_agree (j : J)
    (i : Fin (cut ((Finset.univ, o) : Shape J d.budget) (region d o j)).2.1.val)
    (r : State X Y n) :
    d.Agree (sites d (region d o j))
        (d.preTest (fullWord d o x) r (place o j i).val)
        (d.preTest (part o x j) r i.val) ∧
      d.Agree (sites d (region d o j))
        (d.preTest (fullWord d o x) r ((place o j i).val + 1))
        (d.preTest (part o x j) r (i.val + 1)) := by
  have h := restrict_drop d (fullWord d o x) (region d o j) i
  simp only [preTest_eq]
  exact ⟨h.1 ▸ undo_agree hd hx j _ r, h.2 ▸ undo_agree hd hx j _ r⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma patch_sites {S : Finset J} {l : J} (hl : l ∈ S) {r r' : State X Y n}
    (h : d.Agree (sites d S) r r') : d.Agree (d.rules l).patch r r' := fun z hz =>
  h z (Finset.subset_biUnion_of_mem (fun l => (d.rules l).patch) hl hz)

include hd hx in
omit [DecidableEq X] [DecidableEq Y] in
lemma density_part (j : J)
    (i : Fin (cut ((Finset.univ, o) : Shape J d.budget) (region d o j)).2.1.val)
    (r : State X Y n) :
    d.attemptDensity (fullWord d o x) r (place o j i) = d.attemptDensity (part o x j) r i := by
  have h := patch_sites (place_label j i) (preTest_agree hd hx j i r).1
  have h' := agree_patch hd _ h
  refine (attemptDensity_eq d _ r _).trans
    (Eq.trans ?_ (attemptDensity_eq d (part o x j) r i).symm)
  change density d ((fullWord d o x).attempt (place o j i))
      (d.preTest (fullWord d o x) r (place o j i).val) =
    density d ((fullWord d o x).attempt (place o j i)) (d.preTest (part o x j) r i.val)
  unfold density
  split
  · exact h'.1
  · exact h'.2.1 _

include hd hx in
omit [DecidableEq X] [DecidableEq Y] in
lemma jacFactor_part (j : J)
    (i : Fin (cut ((Finset.univ, o) : Shape J d.budget) (region d o j)).2.1.val)
    (r : State X Y n) :
    jacFactor d ((fullWord d o x).attempt (place o j i))
        (d.preTest (fullWord d o x) r ((place o j i).val + 1)) =
      jacFactor d ((part o x j).attempt i) (d.preTest (part o x j) r (i.val + 1)) := by
  have h := patch_sites (place_label j i) (preTest_agree hd hx j i r).2
  change _ = jacFactor d ((fullWord d o x).attempt (place o j i))
    (d.preTest (part o x j) r (i.val + 1))
  unfold jacFactor
  split
  · rfl
  · exact hd.jacLocal _ _ _ _ h

include hd hx in
omit [DecidableEq X] [DecidableEq Y] in
/-- The joint Jacobian is the product of the Jacobians of the histories. -/
lemma jacobian_factor (r : State X Y n) :
    d.jacobian (fullWord d o x) r = ∏ j, d.jacobian (part o x j) r := by
  rw [jacobian_eq]
  refine (prod_positions ((Finset.univ, o) : Shape J d.budget) (region d o)
    (fun _ _ _ => owned_disjoint d.rules) (fun k => jacFactor d ((fullWord d o x).attempt k)
      (d.preTest (fullWord d o x) r (k.val + 1))) (fun k hk => ?_)).trans
    (Finset.prod_congr rfl fun j _ => ?_)
  · unfold jacFactor
    split
    · rfl
    · rename_i mark hm
      have h := failing_of_attempt hx ((fullWord d o x).attempt k)
        (List.mem_ofFn.mpr ⟨k, rfl⟩) (by rw [hm]; rfl)
      obtain ⟨j, -, -, hj⟩ := exists_owner d.rules h
      exact absurd hj (hk j)
  · rw [jacobian_eq]
    exact Finset.prod_congr rfl fun i _ => jacFactor_part hd hx j i r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma last_part (j : J)
    (i : Fin (cut ((Finset.univ, o) : Shape J d.budget) (region d o j)).2.1.val) :
    d.last (fullWord d o x) (place o j i) ↔ d.last (part o x j) i := by
  have hmono : ∀ a b : Fin (cut ((Finset.univ, o) : Shape J d.budget)
      (region d o j)).2.1.val, a < b → place o j a < place o j b := by
    have h : (pos ((Finset.univ, o) : Shape J d.budget) (region d o j)).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange _).filter _
    exact List.pairwise_iff_get.mp h
  constructor
  · intro h b hb
    exact h (place o j b) (hmono i b hb)
  · intro h k hk he
    have hkS : k ∈ pos ((Finset.univ, o) : Shape J d.budget) (region d o j) :=
      (mem_pos _ _ _).mpr (show (o.2 k).1 ∈ region d o j from
        (show (o.2 k).1 = (o.2 (place o j i)).1 from he) ▸ place_label j i)
    obtain ⟨b, hb⟩ := List.get_of_mem hkS
    have hb' : place o j b = k := hb
    rcases lt_trichotomy i b with hib | hib | hib
    · exact h b hib (show ((fullWord d o x).attempt (place o j b)).1 =
        ((fullWord d o x).attempt (place o j i)).1 from hb' ▸ he)
    · exact absurd hk (by rw [← hb', ← hib]; exact lt_irrefl _)
    · have := hmono b i hib
      rw [hb'] at this
      exact absurd (this.trans hk) (lt_irrefl _)

include hd hx in
omit [DecidableEq X] [DecidableEq Y] in
/-- The pre-test state of a last attempt agrees with the endpoint on its patch. -/
lemma last_density (k : Fin o.1.val) (hk : d.last (fullWord d o x) k) (r : State X Y n) :
    d.attemptDensity (fullWord d o x) r k = (d.rules (o.2 k).1).pass r := by
  have hg := hx.good
  have hlast : ∀ k', k < k' → (o.2 k').1 ≠ (o.2 k).1 := hk
  have hsucc := last_success (rules := d.rules) hg k hlast
  have hnone : ((fullWord d o x).attempt k).2 = none := by
    have h := (attempt_outcome hx k).trans hsucc
    exact Option.not_isSome_iff_eq_none.mp (by simp [h])
  have hagree : d.Agree (d.rules (o.2 k).1).patch
      (d.preTest (fullWord d o x) r k.val) r := by
    rw [preTest_eq]
    have h := undoList_agree hd (d.rules (o.2 k).1).patch (fun _ => false)
      ((fullWord d o x).attempts.drop k.val) (by simp) (fun a ha _ hs => ?_) r
    · rwa [List.filter_false] at h
    obtain ⟨i, hi, rfl⟩ := (mem_drop_ofFn _ _ _).mp ha
    have hf : (o.2 i).2 = true := (attempt_outcome hx i).symm.trans hs
    have hki : k < i := by
      refine lt_of_le_of_ne (Fin.le_def.mpr hi) fun e => ?_
      rw [← e, hsucc] at hf
      exact Bool.false_ne_true hf
    have hfar := last_far (rules := d.rules) hg k hlast i hki hf
    rw [Finset.disjoint_left]
    intro z hz hzp
    exact hfar ((mem_neighbours _ _ _).mpr (Or.inr (Finset.ne_empty_of_mem
      (Finset.mem_inter.mpr ⟨moving_subset hd _ hz, hzp⟩))))
  have h := (agree_patch hd _ hagree).1
  rw [attemptDensity_eq]
  unfold density
  rw [hnone]
  exact h

open Classical in
include hd hx in
omit [DecidableEq X] [DecidableEq Y] in
/-- The attempt densities: pass probabilities at the endpoint from the last
successes, and the earlier attempts of the histories. -/
lemma density_factor (r : State X Y n) :
    (∏ k, d.attemptDensity (fullWord d o x) r k) =
      (∏ l, (d.rules l).pass r) * ∏ j, ∏ i : Fin (part o x j).1.2.1.val,
        if d.last (part o x j) i then 1 else d.attemptDensity (part o x j) r i := by
  have hg := hx.good
  have hsplit : (∏ k, d.attemptDensity (fullWord d o x) r k) =
      (∏ k, if d.last (fullWord d o x) k then d.attemptDensity (fullWord d o x) r k else 1) *
      ∏ k, if d.last (fullWord d o x) k then 1 else d.attemptDensity (fullWord d o x) r k := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    split <;> simp
  rw [hsplit]
  congr 1
  · rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun k _ => (o.2 k).1) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => ?_) (fun l _ => ?_) (fun k hk => ?_)
    · rcases lt_trichotomy a b with hab | hab | hab
      · exact absurd h.symm ((Finset.mem_filter.mp ha).2 b hab)
      · exact hab
      · exact absurd h ((Finset.mem_filter.mp hb).2 a hab)
    · obtain ⟨k, hk⟩ := exists_attempt (rules := d.rules) hg l
      have hne : (Finset.univ.filter fun k => (o.2 k).1 = l).Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      have hm := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb h => ?_⟩, hm⟩
      have h' : (o.2 b).1 = l := (show (o.2 b).1 = _ from h).trans hm
      exact absurd (Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))
        (not_le.mpr hb)
    · exact last_density hd hx k (Finset.mem_filter.mp hk).2 r
  · refine (prod_positions ((Finset.univ, o) : Shape J d.budget) (region d o)
      (fun _ _ _ => owned_disjoint d.rules) (fun k => if d.last (fullWord d o x) k then 1
        else d.attemptDensity (fullWord d o x) r k) (fun k hk => ?_)).trans
      (Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_)
    · refine ite_eq_left fun b hb he => ?_
      obtain ⟨i, hi, hn⟩ := again_near (rules := d.rules) hg k b hb he
      have ha : (o.2 i).1 ∈ failing d o := by
        rw [mem_shape_failures, ← hi]
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      obtain ⟨j, hj, hc, -⟩ := exists_owner d.rules ha
      exact hk j (neighbours_subset_owned d.rules hj hc hn)
    · refine ite_congr (propext (last_part j i)) (fun _ => rfl) fun _ => ?_
      exact density_part hd hx j i r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma part_failures (j l : J) (hl : l ∈ (part o x j).1.failures) :
    l ∈ failing d o ∧ l ∈ region d o j := by
  have h : (l, true) ∈ outList (cut ((Finset.univ, o) : Shape J d.budget) (region d o j)).2 :=
    (mem_shape_failures _ _).mp hl
  rw [outList_cut] at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨(mem_shape_failures _ _).mpr h1, of_decide_eq_true h2⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma mem_part_failures (j l : J) (hl : l ∈ failing d o) (hr : l ∈ region d o j) :
    l ∈ (part o x j).1.failures := by
  have h : (l, true) ∈ outList (cut ((Finset.univ, o) : Shape J d.budget) (region d o j)).2 := by
    rw [outList_cut]
    exact List.mem_filter.mpr ⟨(mem_shape_failures _ _).mp hl, decide_eq_true hr⟩
  exact (mem_shape_failures _ _).mpr h

include hd hx in
omit [DecidableEq X] [DecidableEq Y] in
/-- A cutoff of a history is assigned to it, and reads its own undone state. -/
lemma cutoff_part (j : J) (z : X ⊕ Y) (hz : z ∈ d.cutoffsFor (part o x j)) :
    (∃ a ∈ failing d o, a ∈ region d o j ∧ d.cutoffPatch z ⊆ (d.rules a).patch ∧
        (d.cutoffPatch z ∩ (d.rules a).moving).Nonempty) ∧
      ∀ r, d.cutoff z ((fullWord d o x).undo r) = d.cutoff z ((part o x j).undo r) := by
  obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hz).2
  have hw' := Finset.mem_inter.mp hw
  obtain ⟨a, ha, hwa⟩ := Finset.mem_biUnion.mp hw'.2
  obtain ⟨haF, haS⟩ := part_failures j a ha
  have hne : (d.cutoffPatch z ∩ (d.rules a).moving).Nonempty :=
    ⟨w, Finset.mem_inter.mpr ⟨hw'.1, hwa⟩⟩
  have hsub := hd.cutoffPatch z a hne
  refine ⟨⟨a, haF, haS, hsub, hne⟩, fun r => hd.cutoffLocal z _ _ fun v hv => ?_⟩
  have h := undo_agree hd hx j 0 r
  rw [List.drop_zero] at h
  rw [word_undo, word_undo,
    show (part o x j).attempts = _ from restrict_attempts d (fullWord d o x) (region d o j)]
  exact h v (Finset.subset_biUnion_of_mem (fun l => (d.rules l).patch) haS (hsub hv))

include hd hx in
/-- The incoming cutoffs: each belongs to at most one history, the others are
unchanged. -/
lemma cutoff_factor (r : State X Y n) :
    (∏ z, d.cutoff z ((fullWord d o x).undo r)) =
      (∏ j, ∏ z ∈ d.cutoffsFor (part o x j), d.cutoff z ((part o x j).undo r)) *
        ∏ z ∈ Finset.univ \ d.cutoffsFor (fullWord d o x), d.cutoff z r := by
  have hmov : ∀ a ∈ failing d o, (d.rules a).moving ⊆ (fullWord d o x).moving :=
    fun a ha => Finset.subset_biUnion_of_mem (fun a => (d.rules a).moving) ha
  have hU : d.cutoffsFor (fullWord d o x) =
      Finset.univ.biUnion fun j => d.cutoffsFor (part o x j) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hz
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hz).2
      have hw' := Finset.mem_inter.mp hw
      obtain ⟨a, ha, hwa⟩ := Finset.mem_biUnion.mp hw'.2
      obtain ⟨j, -, -, hj⟩ := exists_owner d.rules (show a ∈ failing d o from ha)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w,
        Finset.mem_inter.mpr ⟨hw'.1, Finset.mem_biUnion.mpr ⟨a, ?_, hwa⟩⟩⟩⟩
      exact mem_part_failures j a ha hj
    · rintro ⟨j, hz⟩
      obtain ⟨⟨a, haF, -, -, w, hw⟩, -⟩ := cutoff_part hd hx j z hz
      have hw' := Finset.mem_inter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w,
        Finset.mem_inter.mpr ⟨hw'.1, hmov a haF hw'.2⟩⟩
  have hdisj : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint
      fun j => d.cutoffsFor (part o x j) := by
    intro j _ k _ hjk
    refine Finset.disjoint_left.mpr fun z hj hk => hjk ?_
    obtain ⟨⟨a, haF, haS, hsub, -⟩, -⟩ := cutoff_part hd hx j z hj
    obtain ⟨⟨b, -, hbS, -, w, hw⟩, -⟩ := cutoff_part hd hx k z hk
    have hw' := Finset.mem_inter.mp hw
    have hba : b ∈ neighbours d.rules a := by
      refine (mem_neighbours _ _ _).mpr (Or.inr (Finset.ne_empty_of_mem
        (Finset.mem_inter.mpr ⟨hsub hw'.1, moving_subset hd _ hw'.2⟩)))
    obtain ⟨hc, -⟩ := mem_owned d.rules haS
    have hac := owned_near d.rules haF (self_mem_neighbours d.rules a) haS
    exact owned_disjoint d.rules (neighbours_subset_owned d.rules hc hac hba) hbS
  rw [← Finset.prod_sdiff (Finset.subset_univ (d.cutoffsFor (fullWord d o x))), mul_comm]
  congr 1
  · rw [hU, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun z hz =>
      (cutoff_part hd hx j z hz).2 r
  · refine Finset.prod_congr rfl fun z hz => hd.cutoffLocal z _ _ ?_
    have hfar : ¬ (d.cutoffPatch z ∩ (fullWord d o x).moving).Nonempty := fun h =>
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [word_undo]
    have h := undoList_agree hd (d.cutoffPatch z) (fun _ => false) (fullWord d o x).attempts
      (by simp) (fun a ha _ hs => ?_) r
    · rwa [List.filter_false] at h
    refine Finset.disjoint_left.mpr fun w hw hwp => hfar ⟨w, Finset.mem_inter.mpr ⟨hwp, ?_⟩⟩
    exact hmov a.1 (failing_of_attempt hx a ha hs) hw

end

end SigmaModel.HistoryJointLaw
