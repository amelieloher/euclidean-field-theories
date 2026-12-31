module

public import SigmaModel.Proofs.Hist.JointLaw.Runs
public import Mathlib.Data.List.FinRange

/-!
# p.cpt.history/joint, runs and compatible histories (P2:L1835–1837, L1857, L1864)

A full run is coded by its outcome word. Its collection is read on the restricted
words. Given a valid collection which some run produces, every choice of
priorities for which the histories are runs has exactly one interleaving.
-/

@[expose] public section

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact

noncomputable section

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {budget : ℕ}
variable (rules : J → MoveRule X Y B block obsBlock n)

/-- The length and the labelled binary outcomes of a word. -/
abbrev Out (J : Type) (budget : ℕ) := Σ m : Fin (budget + 1), Fin m.val → J × Bool

def outList (o : Out J budget) : List (J × Bool) := List.ofFn o.2

omit [Fintype J] [LinearOrder J] in
lemma outList_injective : Function.Injective (outList (J := J) (budget := budget)) := by
  rintro ⟨⟨m, hm⟩, f⟩ ⟨⟨m', hm'⟩, f'⟩ h
  have h' := List.ofFn_inj'.mp h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h'
  obtain rfl := eq_of_heq h2
  rfl

omit [Fintype J] [LinearOrder J] in
lemma exists_outList (L : List (J × Bool)) (hL : L.length ≤ budget) :
    ∃ o : Out J budget, outList o = L :=
  ⟨⟨⟨L.length, Nat.lt_succ_of_le hL⟩, L.get⟩, List.ofFn_get L⟩

/-- The code of an unoccupied slot. -/
def emptyShape : Shape J budget := (∅, ⟨0, Fin.elim0⟩)

/-- The positions of the labels in `A`. -/
def pos (s : Shape J budget) (A : Finset J) : List (Fin s.2.1.val) :=
  (List.finRange s.2.1.val).filter fun i => (s.2.2 i).1 ∈ A

/-- The shape of the restriction to `A`. -/
def cut (s : Shape J budget) (A : Finset J) : Shape J budget :=
  (A, ⟨⟨(pos s A).length, Nat.lt_succ_of_le <| (List.length_filter_le _ _).trans <| by
    simpa using Nat.le_of_lt_succ s.2.1.isLt⟩, fun i => s.2.2 ((pos s A).get i)⟩)

omit [Fintype J] in
lemma pos_nodup (s : Shape J budget) (A : Finset J) : (pos s A).Nodup :=
  (List.nodup_finRange _).filter _

omit [Fintype J] in
lemma mem_pos (s : Shape J budget) (A : Finset J) (i : Fin s.2.1.val) :
    i ∈ pos s A ↔ (s.2.2 i).1 ∈ A := by
  simp [pos]

omit [Fintype J] in
lemma outList_cut (s : Shape J budget) (A : Finset J) :
    outList (cut s A).2 = (outList s.2).filter (fun a => a.1 ∈ A) := by
  have h : outList (cut s A).2 = (pos s A).map s.2.2 := by
    change List.ofFn (s.2.2 ∘ (pos s A).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [h, outList, List.ofFn_eq_map, List.filter_map]
  rfl

omit [Fintype J] in
lemma cut_empty (s : Shape J budget) : cut s ∅ = emptyShape := by
  have h : outList (cut s ∅).2 = outList (emptyShape (J := J) (budget := budget)).2 := by
    rw [outList_cut]
    simp [outList, emptyShape]
  exact Prod.ext rfl (outList_injective h)

omit [LinearOrder J] [Fintype J] in
lemma mem_failures [DecidableEq J] (s : Shape J budget) (l : J) :
    l ∈ (Finset.univ.filter fun i => (s.2.2 i).2 = true).image (fun i => (s.2.2 i).1) ↔
      (l, true) ∈ outList s.2 := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, outList,
    List.mem_ofFn]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Prod.ext rfl hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi], by rw [hi]⟩

omit [Fintype J] in
lemma mem_shape_failures (s : Shape J budget) (l : J) :
    l ∈ s.failures ↔ (l, true) ∈ outList s.2 :=
  mem_failures s l

/-! ### Components in the square of the graph -/

lemma mem_neighbours (j k : J) : k ∈ neighbours rules j ↔ k = j ∨ adjacent rules j k := by
  classical
  simp [neighbours]

lemma self_mem_neighbours (j : J) : j ∈ neighbours rules j :=
  (mem_neighbours rules j j).mpr (Or.inl rfl)

lemma neighbours_comm {j k : J} (h : k ∈ neighbours rules j) : j ∈ neighbours rules k := by
  rw [mem_neighbours] at h ⊢
  rcases h with rfl | h
  · exact Or.inl rfl
  · refine Or.inr ?_
    unfold adjacent at h ⊢
    rwa [Finset.inter_comm]

/-- A step between failing labels in the square of the graph. -/
def Link (F : Finset J) (a b : J) : Prop := a ∈ F ∧ b ∈ F ∧ squareAdjacent rules a b

open Classical in
def comp (F : Finset J) (j : J) : Finset J :=
  F.filter (Relation.ReflTransGen (Link rules F) j)

open Classical in
/-- The closed neighbourhood of the component whose least label is `j`. -/
def owned (F : Finset J) (j : J) : Finset J :=
  if j ∈ F ∧ ∀ k ∈ comp rules F j, j ≤ k then Hist.neighbourhood rules (comp rules F j)
  else ∅

lemma link_symm (F : Finset J) : Std.Symm (Link rules F) :=
  ⟨fun _ _ h => ⟨h.2.1, h.1, by
    have := h.2.2
    unfold squareAdjacent at this ⊢
    rwa [Finset.inter_comm]⟩⟩

lemma reach_symm {F : Finset J} {a b : J} (h : Relation.ReflTransGen (Link rules F) a b) :
    Relation.ReflTransGen (Link rules F) b a := by
  have := link_symm rules F
  exact Std.Symm.symm _ _ h

lemma mem_comp {F : Finset J} {j k : J} :
    k ∈ comp rules F j ↔ k ∈ F ∧ Relation.ReflTransGen (Link rules F) j k := by
  classical
  simp [comp]

lemma self_mem_comp {F : Finset J} {j : J} (hj : j ∈ F) : j ∈ comp rules F j :=
  (mem_comp rules).mpr ⟨hj, .refl⟩

lemma comp_eq {F : Finset J} {j k : J} (h : k ∈ comp rules F j) :
    comp rules F k = comp rules F j := by
  rw [mem_comp] at h
  ext l
  rw [mem_comp, mem_comp]
  exact and_congr_right fun _ => ⟨fun hl => h.2.trans hl,
    fun hl => (reach_symm rules h.2).trans hl⟩

lemma mem_owned {F : Finset J} {j l : J} (h : l ∈ owned rules F j) :
    (j ∈ F ∧ ∀ k ∈ comp rules F j, j ≤ k) ∧
      ∃ b ∈ comp rules F j, l ∈ neighbours rules b := by
  unfold owned at h
  split at h
  · rename_i hc
    exact ⟨hc, Finset.mem_biUnion.mp h⟩
  · exact absurd h (Finset.notMem_empty _)

/-- A failing label near an owned set belongs to its component. -/
lemma owned_near {F : Finset J} {a j l : J} (ha : a ∈ F) (hl : l ∈ neighbours rules a)
    (h : l ∈ owned rules F j) : a ∈ comp rules F j := by
  obtain ⟨-, b, hb, hlb⟩ := mem_owned rules h
  have hb' := (mem_comp rules).mp hb
  exact (mem_comp rules).mpr ⟨ha, hb'.2.trans <| .single
    ⟨hb'.1, ha, l, Finset.mem_inter.mpr ⟨hlb, hl⟩⟩⟩

lemma neighbours_subset_owned {F : Finset J} {a j : J} (hj : j ∈ F ∧
    ∀ k ∈ comp rules F j, j ≤ k) (ha : a ∈ comp rules F j) :
    neighbours rules a ⊆ owned rules F j := by
  intro l hl
  unfold owned
  rw [ite_eq_left hj]
  exact Finset.mem_biUnion.mpr ⟨a, ha, hl⟩

lemma owned_disjoint {F : Finset J} {j k l : J} (hj : l ∈ owned rules F j)
    (hk : l ∈ owned rules F k) : j = k := by
  obtain ⟨hcj, -⟩ := mem_owned rules hj
  obtain ⟨hck, b, hb, hlb⟩ := mem_owned rules hk
  have h := owned_near rules ((mem_comp rules).mp hb).1 hlb hj
  have e : comp rules F j = comp rules F k :=
    (comp_eq rules h).symm.trans (comp_eq rules hb)
  exact le_antisymm (hcj.2 k (e ▸ self_mem_comp rules hck.1))
    (hck.2 j (e ▸ self_mem_comp rules hcj.1))

lemma exists_owner {F : Finset J} {a : J} (ha : a ∈ F) :
    ∃ j, (j ∈ F ∧ ∀ k ∈ comp rules F j, j ≤ k) ∧ a ∈ comp rules F j ∧
      a ∈ owned rules F j := by
  have hne : (comp rules F a).Nonempty := ⟨a, self_mem_comp rules ha⟩
  have hm := (comp rules F a).min'_mem hne
  have he := comp_eq rules hm
  have hj : (comp rules F a).min' hne ∈ F ∧
      ∀ k ∈ comp rules F ((comp rules F a).min' hne), (comp rules F a).min' hne ≤ k :=
    ⟨((mem_comp rules).mp hm).1, fun k hk => Finset.min'_le _ _ ((Finset.ext_iff.mp he k).mp hk)⟩
  have hac : a ∈ comp rules F ((comp rules F a).min' hne) :=
    (Finset.ext_iff.mp he a).mpr (self_mem_comp rules ha)
  exact ⟨_, hj, hac, neighbours_subset_owned rules hj hac (self_mem_neighbours rules a)⟩

/-! ### Words -/

lemma foldl_pending (S : Finset J) (l : List (Attempt rules)) :
    ∀ A : Finset J,
      l.foldl (fun A a => match a.2 with
        | none => A.erase a.1
        | some _ => A ∪ (neighbours rules a.1 ∩ S)) A =
      (l.map fun a => (a.1, a.2.isSome)).foldl (step rules S) A := by
  induction l with
  | nil => intro A; rfl
  | cons a l ih =>
    intro A
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
    congr 1
    obtain ⟨j, m⟩ := a
    cases m <;> rfl

lemma valid_iff (g : Word rules (budget := budget)) :
    g.Valid ↔ (∀ j ∈ g.1.1, 0 ≤ g.priority j ∧ g.priority j ≤ 1) ∧
      (∀ i, (g.2.2 i).isRight = (g.1.2.2 i).2) ∧
      Good rules g.priority g.1.1 g.1.1 (outList g.1.2) := by
  have hsome : ∀ i, (g.attempt i).2.isSome = (g.2.2 i).isRight := by
    intro i
    change (g.2.2 i).getRight?.isSome = _
    cases g.2.2 i <;> rfl
  refine and_congr_right fun _ => ?_
  have hkey : (∀ i, (g.2.2 i).isRight = (g.1.2.2 i).2) →
      g.attempts.map (fun a => (a.1, a.2.isSome)) = outList g.1.2 := by
    intro hm
    rw [Word.attempts, List.map_ofFn, outList]
    exact congrArg List.ofFn (funext fun i => Prod.ext rfl ((hsome i).trans (hm i)))
  have hpend : (∀ i, (g.2.2 i).isRight = (g.1.2.2 i).2) → ∀ k,
      g.pending k = ((outList g.1.2).take k).foldl (step rules g.1.1) g.1.1 := by
    intro hm k
    exact (foldl_pending rules _ _ _).trans (by rw [List.map_take, hkey hm])
  have hlen : (outList g.1.2).length = g.1.2.1.val := List.length_ofFn
  have hget : ∀ i : Fin (outList g.1.2).length,
      (outList g.1.2).get i = g.1.2.2 (i.cast hlen) := fun i => List.get_ofFn _ i
  have hfull : (∀ i, (g.2.2 i).isRight = (g.1.2.2 i).2) →
      g.pending g.1.2.1.val =
        (outList g.1.2).foldl (step rules g.1.1) g.1.1 := by
    intro hm
    rw [hpend hm, List.take_of_length_le hlen.le]
  constructor
  · rintro ⟨h, hend⟩
    have hm : ∀ i, (g.2.2 i).isRight = (g.1.2.2 i).2 := fun i => (hsome i).symm.trans (h i).2.1
    refine ⟨hm, (good_iff rules _ _ _ _).mpr ⟨fun i => ?_, (hfull hm) ▸ hend⟩⟩
    have hi := h (i.cast hlen)
    rw [hget]
    exact hpend hm i.val ▸ ⟨hi.1, hi.2.2⟩
  · rintro ⟨hm, hg⟩
    rw [good_iff] at hg
    refine ⟨fun i => ?_, (hfull hm).trans hg.2⟩
    have hi := hg.1 (i.cast hlen.symm)
    rw [hget] at hi
    exact ⟨(hpend hm i.val).symm ▸ hi.1, (hsome i).trans (hm i),
      (hpend hm i.val).symm ▸ hi.2⟩

/-- The collection slot coded by a shape and its variables. -/
def slot (s : Shape J budget) (x : (s.1 → ℝ) × Marks rules s) :
    Unit ⊕ Word rules (budget := budget) :=
  if s.1 = ∅ then Sum.inl () else Sum.inr ⟨s, x⟩

/-- The variables of the restriction of a word. -/
def readAt (s : Shape J budget) (x : (s.1 → ℝ) × Marks rules s) (A : Finset J) :
    ((cut s A).1 → ℝ) × Marks rules (cut s A) :=
  (fun l => Word.priority (rules := rules) ⟨s, x⟩ l, fun i => x.2 ((pos s A).get i))

omit [Fintype J] in
lemma slot_readAt (s : Shape J budget) (x : (s.1 → ℝ) × Marks rules s) (A : Finset J) :
    slot rules (cut s A) (readAt rules s x A) =
      if A = ∅ then Sum.inl ()
      else Sum.inr (Word.restrict (rules := rules) ⟨s, x⟩ A) := by
  unfold slot
  change (if A = ∅ then _ else _) = _
  split
  · rfl
  · rfl

/-- The codes of the slots of the collection of a full word. -/
def code (o : Out J budget) (j : J) : Shape J budget :=
  cut (Finset.univ, o) (owned rules (Shape.failures (J := J) (budget := budget)
    (Finset.univ, o)) j)

lemma collection_eq (o : Out J budget)
    (x : (↥(Finset.univ : Finset J) → ℝ) × Marks rules ((Finset.univ, o) : Shape J budget)) :
    Word.collection (rules := rules) (budget := budget) ⟨(Finset.univ, o), x⟩ =
      fun j => slot rules (code rules o j) (readAt rules (Finset.univ, o) x
        (owned rules (Shape.failures (J := J) (budget := budget) (Finset.univ, o)) j)) := by
  classical
  funext j
  refine Eq.trans ?_ (slot_readAt rules _ _ _).symm
  set F := Shape.failures (J := J) (budget := budget) (Finset.univ, o) with hF
  set g : Word rules (budget := budget) := ⟨(Finset.univ, o), x⟩ with hg
  have hc : g.component j = comp rules F j := by
    ext k
    simp only [Word.component, comp, Finset.mem_filter]
    rfl
  have hu : Word.collection g j =
      if j ∈ F ∧ ∀ k ∈ comp rules F j, j ≤ k then
        Sum.inr (g.restrict (Hist.neighbourhood rules (comp rules F j)))
      else Sum.inl () := by
    rw [← hc]
    unfold Word.collection
    congr
  rw [hu]
  by_cases h : j ∈ F ∧ ∀ k ∈ comp rules F j, j ≤ k
  · have ho : owned rules F j = Hist.neighbourhood rules (comp rules F j) := by
      unfold owned
      rw [ite_eq_left h]
    have hne : owned rules F j ≠ ∅ :=
      Finset.ne_empty_of_mem <| neighbours_subset_owned rules h
        (self_mem_comp rules h.1) (self_mem_neighbours rules j)
    rw [ite_eq_left h, ite_eq_right hne, ho]
  · have ho : owned rules F j = ∅ := by
      unfold owned
      rw [ite_eq_right h]
    rw [ite_eq_right h, ite_eq_left ho]

/-! ### Families of histories -/

/-- Unoccupied codes are the empty shape. -/
def Adm (f : J → Shape J budget) : Prop := ∀ j, (f j).1 = ∅ → f j = emptyShape

lemma adm_code (o : Out J budget) : Adm (code rules o) := by
  intro j h
  unfold code at h ⊢
  rw [show owned rules _ j = ∅ from h, cut_empty]

omit [Fintype J] in
omit [LinearOrder J] in
lemma outList_adm {f : J → Shape J budget} (hf : Adm f) {j : J} (h : (f j).1 = ∅) :
    outList (f j).2 = [] := by
  rw [hf j h]
  rfl

section Family

variable {rules}
variable {f : J → Shape J budget} (hf : Adm f) {cap : ℕ}
  {x : ∀ j, ((f j).1 → ℝ) × Marks rules (f j)}
  (hx : Collection.Valid cap (fun j => slot rules (f j) (x j)))

include hx in
lemma family_history {j : J} (h : (f j).1 ≠ ∅) :
    Word.IsHistory (rules := rules) (budget := budget) cap ⟨f j, x j⟩ ∧ j ∈ (f j).failures ∧
      ∀ k ∈ (f j).failures, j ≤ k :=
  hx.1 j ⟨f j, x j⟩ (by simp [slot, h])

include hx in
lemma family_disjoint (j k l : J) (hj : l ∈ (f j).1) (hk : l ∈ (f k).1) : j = k := by
  by_contra h
  have h' := hx.2 j k ⟨f j, x j⟩ ⟨f k, x k⟩ h
    (by simp [slot, Finset.ne_empty_of_mem hj]) (by simp [slot, Finset.ne_empty_of_mem hk])
  exact Finset.disjoint_left.mp h' hj hk

include hx in
lemma family_neighbours {j a : J} (hne : (f j).1 ≠ ∅) (ha : a ∈ (f j).failures) :
    neighbours rules a ⊆ (f j).1 := by
  have h := (family_history hx hne).1.2.2.1
  intro l hl
  have h' : (f j).1 = Hist.neighbourhood rules (f j).failures := h
  rw [h']
  exact Finset.mem_biUnion.mpr ⟨a, ha, hl⟩

include hf hx in
lemma family_fail {j : J} {a : J × Bool} (ha : a ∈ outList (f j).2) (h2 : a.2 = true) :
    (f j).1 ≠ ∅ ∧ a.1 ∈ (f j).failures ∧ neighbours rules a.1 ⊆ (f j).1 := by
  have hne : (f j).1 ≠ ∅ := fun h => by
    rw [outList_adm hf h] at ha
    exact List.not_mem_nil ha
  have hm : a.1 ∈ (f j).failures := by
    rw [mem_shape_failures, ← h2]
    exact ha
  exact ⟨hne, hm, family_neighbours hx hne hm⟩

include hf hx in
lemma family_merge (p : J → ℝ)
    (hp : ∀ j, Good rules p (f j).1 (f j).1 (outList (f j).2)) :
    ∃ L, Good rules p Finset.univ Finset.univ L ∧
      (∀ j, L.filter (fun a => a.1 ∈ (f j).1) = outList (f j).2) ∧
      (∀ a ∈ L, a.2 = true → ∃ j, a ∈ outList (f j).2) ∧
      L.length = (∑ j, (outList (f j).2).length) +
        (Finset.univ \ Finset.univ.biUnion fun j => (f j).1).card := by
  obtain ⟨L, hL, h1, h2, h3⟩ := good_merge rules p (fun j => (f j).1) (family_disjoint hx) _
    (fun j => outList (f j).2) (fun j => (f j).1)
    (Finset.univ \ Finset.univ.biUnion fun j => (f j).1) rfl
    (fun j a ha h => (family_fail hf hx ha h).2.2) (fun _ => subset_rfl) hp
    (fun l hl j hj => (Finset.mem_sdiff.mp hl).2 <|
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)] at hL
  exact ⟨L, hL, h1, h2, h3⟩

include hf hx in
/-- A word with the restrictions of the family has the family as its collection. -/
lemma code_of_restrictions (o : Out J budget)
    (hfil : ∀ j, (outList o).filter (fun a => a.1 ∈ (f j).1) = outList (f j).2)
    (hfail : ∀ a ∈ outList o, a.2 = true → ∃ j, a ∈ outList (f j).2) :
    code rules o = f := by
  set F := Shape.failures (J := J) (budget := budget) (Finset.univ, o) with hF
  have hFm : ∀ l, l ∈ F ↔ ∃ j, l ∈ (f j).failures := by
    intro l
    rw [hF, mem_shape_failures]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := hfail _ h rfl
      exact ⟨j, (mem_shape_failures _ _).mpr hj⟩
    · rintro ⟨j, hj⟩
      rw [mem_shape_failures, ← hfil j] at hj
      exact List.mem_of_mem_filter hj
  have hne : ∀ {j l}, l ∈ (f j).failures → (f j).1 ≠ ∅ := fun {j l} h =>
    (family_fail hf hx (a := (l, true)) ((mem_shape_failures _ _).mp h) rfl).1
  have hsub : ∀ {j l}, l ∈ (f j).failures → neighbours rules l ⊆ (f j).1 := fun h =>
    family_neighbours hx (hne h) h
  have hcomp : ∀ j k, k ∈ (f j).failures → comp rules F k = (f j).failures := by
    intro j k hk
    apply Finset.Subset.antisymm
    · intro l hl
      obtain ⟨-, hr⟩ := (mem_comp rules).mp hl
      clear hl
      induction hr with
      | refl => exact hk
      | @tail b c _ hbc ih =>
        obtain ⟨i, hi⟩ := (hFm c).mp hbc.2.1
        obtain ⟨m, hm⟩ := hbc.2.2
        have hm' := Finset.mem_inter.mp hm
        obtain rfl := family_disjoint hx j i m (hsub ih hm'.1) (hsub hi hm'.2)
        exact hi
    · intro l hl
      have hc := (family_history hx (hne hk)).1.2.1.2 k hk l hl
      refine (mem_comp rules).mpr ⟨(hFm l).mpr ⟨j, hl⟩, ?_⟩
      refine Relation.ReflTransGen.mono ?_ _ _ hc
      intro a b h
      exact ⟨(hFm a).mpr ⟨j, h.1⟩, (hFm b).mpr ⟨j, h.2.1⟩, h.2.2⟩
  have howned : ∀ k, owned rules F k = (f k).1 := by
    intro k
    by_cases hk : (f k).1 = ∅
    · rw [hk, ← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨l, hl⟩
      obtain ⟨⟨hkF, hmin⟩, -⟩ := mem_owned rules hl
      obtain ⟨j, hj⟩ := (hFm k).mp hkF
      have hjk : j = k := by
        have h := family_history hx (hne hj)
        exact le_antisymm (h.2.2 k hj) (hmin j (hcomp j k hj ▸ h.2.1))
      exact hne hj (hjk ▸ hk)
    · have h := family_history hx hk
      have hc := hcomp k k h.2.1
      have hcond : k ∈ F ∧ ∀ l ∈ comp rules F k, k ≤ l :=
        ⟨(hFm k).mpr ⟨k, h.2.1⟩, fun l hl => h.2.2 l (hc ▸ hl)⟩
      unfold owned
      rw [ite_eq_left hcond, hc]
      exact (h.1.2.2.1).symm
  funext k
  unfold code
  rw [← hF, howned]
  refine Prod.ext rfl (outList_injective ?_)
  rw [outList_cut]
  exact hfil k

end Family

/-- Among the words with a given realised collection exactly one is a run for
given priorities. -/
lemma existsUnique_code {f : J → Shape J budget} (hf : Adm f) {cap : ℕ}
    {x₀ : ∀ j, ((f j).1 → ℝ) × Marks rules (f j)}
    (hx : Collection.Valid cap (fun j => slot rules (f j) (x₀ j)))
    (g₀ : Word rules (budget := budget)) (hg₀ : g₀.Valid) (hfull : g₀.1.1 = Finset.univ)
    (hcoll : g₀.collection = fun j => slot rules (f j) (x₀ j))
    (p : J → ℝ) (hp : ∀ j, Good rules p (f j).1 (f j).1 (outList (f j).2)) :
    ∃! o : Out J budget, code rules o = f ∧
      Good rules p Finset.univ Finset.univ (outList o) := by
  obtain ⟨⟨S, o₀⟩, y⟩ := g₀
  change S = Finset.univ at hfull
  subst hfull
  set g : Word rules (budget := budget) := ⟨(Finset.univ, o₀), y⟩ with hg
  rw [collection_eq] at hcoll
  have hslot := fun j => congrFun hcoll j
  have hcode : code rules o₀ = f := by
    funext j
    have h := congrArg (Sum.elim (fun _ => emptyShape) Sigma.fst) (hslot j)
    have key : ∀ (s : Shape J budget) (z), (s.1 = ∅ → s = emptyShape) →
        Sum.elim (fun _ => emptyShape) Sigma.fst (slot rules s z) = s := by
      intro s z hs
      unfold slot
      split
      · rename_i h
        exact (hs h).symm
      · rfl
    exact (key _ _ (adm_code rules o₀ j)).symm.trans (h.trans (key _ _ (hf j)))
  have hprio : ∀ j, ∀ l ∈ (f j).1,
      Word.priority (rules := rules) ⟨f j, x₀ j⟩ l = g.priority l := by
    intro j l hl
    have hne : (f j).1 ≠ ∅ := Finset.ne_empty_of_mem hl
    have h := congrArg (Sum.elim (fun _ => (0 : ℝ)) fun w => w.priority l) (hslot j)
    have h1 : slot rules (code rules o₀ j) (readAt rules (Finset.univ, o₀) y
        (owned rules (Shape.failures (J := J) (budget := budget) (Finset.univ, o₀)) j)) =
        Sum.inr (g.restrict (owned rules (Shape.failures (J := J) (budget := budget)
          (Finset.univ, o₀)) j)) := by
      refine (slot_readAt rules _ _ _).trans (ite_eq_right fun h => hne ?_)
      have e : (code rules o₀ j).1 = (f j).1 := by rw [hcode]
      exact e.symm.trans h
    have h2 : slot rules (f j) (x₀ j) = Sum.inr ⟨f j, x₀ j⟩ := by simp [slot, hne]
    rw [h1, h2] at h
    have hl' : l ∈ owned rules (Shape.failures (J := J) (budget := budget)
        (Finset.univ, o₀)) j := by
      have e : (code rules o₀ j).1 = (f j).1 := by rw [hcode]
      exact (Finset.ext_iff.mp e l).mpr hl
    refine h.symm.trans ?_
    change (if h : l ∈ owned rules _ j then g.priority l else 0) = _
    rw [dite_eq_left hl']
  have hp₀ : ∀ j, Good rules g.priority (f j).1 (f j).1 (outList (f j).2) := by
    intro j
    by_cases hj : (f j).1 = ∅
    · rw [outList_adm hf hj]
      exact hj
    · have h := ((valid_iff rules _).mp (family_history hx hj).1.1).2.2
      exact (good_congr rules (hprio j) subset_rfl).mp h
  have hg0 : Good rules g.priority Finset.univ Finset.univ (outList o₀) :=
    ((valid_iff rules g).mp hg₀).2.2
  have hfil : ∀ o : Out J budget, code rules o = f → ∀ j,
      (outList o).filter (fun a => a.1 ∈ (f j).1) = outList (f j).2 := by
    intro o ho j
    subst ho
    rw [code, outList_cut]
    rfl
  have hown : ∀ o : Out J budget, code rules o = f → ∀ a ∈ outList o, a.2 = true →
      ∃ j, a.1 ∈ (f j).1 := by
    intro o ho a ha h2
    have haF : a.1 ∈ Shape.failures (J := J) (budget := budget) (Finset.univ, o) := by
      rw [mem_shape_failures, ← h2]
      exact ha
    obtain ⟨j, -, -, hj⟩ := exists_owner rules haF
    exact ⟨j, ho ▸ hj⟩
  obtain ⟨L₀, hL₀, h1, h2, h3⟩ := family_merge hf hx g.priority hp₀
  obtain ⟨L, hL, h1', h2', h3'⟩ := family_merge hf hx p hp
  have he : outList o₀ = L₀ :=
    good_unique rules g.priority (fun j => (f j).1) hg0 hL₀
      (fun j => (hfil o₀ hcode j).trans (h1 j).symm) (hown o₀ hcode)
      (fun a ha h => by
        obtain ⟨j, hj⟩ := h2 a ha h
        rw [← h1 j] at hj
        obtain ⟨i, hi⟩ := h2 a ha h
        exact ⟨j, of_decide_eq_true (List.mem_filter.mp hj).2⟩)
  have hlen : L.length ≤ budget := by
    rw [h3', ← h3, ← he, outList, List.length_ofFn]
    exact Nat.le_of_lt_succ o₀.1.isLt
  obtain ⟨o, ho⟩ := exists_outList L hlen
  have hco : code rules o = f :=
    code_of_restrictions hf hx o (ho ▸ h1') (ho ▸ h2')
  refine ⟨o, ⟨hco, ho ▸ hL⟩, fun o' ho' => outList_injective ?_⟩
  exact good_unique rules p (fun j => (f j).1) ho'.2 (ho ▸ hL)
    (fun j => (hfil o' ho'.1 j).trans (hfil o hco j).symm) (hown o' ho'.1) (hown o hco)

end

end SigmaModel.HistoryJointLaw
