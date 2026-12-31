module

public import SigmaModel.Defs.Hist.Prefix
public import SigmaModel.Statements.Bg.Polymer.TourCount
import SigmaModel.Proofs.Bg.Polymer.Count.Animals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# `HistoryPrefixEndpoints`: the number of prefix traces

P2:L1939–1945. The first `t` selected moves are recorded by their labels with the
per-label attempt indices. Up to commutation of moves at labels which are not
adjacent, there are at most `2 ^ (19 Δ t)` such records, where `Δ` bounds the
degree of the adjacency of labels.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryPrefixEndpoints

/-- Lists of natural numbers of bounded total size. -/
theorem card_natLists_le (F : Finset (List ℕ)) (N : ℕ)
    (h : ∀ l ∈ F, l.sum + l.length ≤ N) : F.card ≤ 2 ^ (N + 1) := by
  classical
  let enc : List ℕ → List Bool := fun l =>
    l.flatMap fun n => List.replicate n true ++ [false]
  let G : Finset (List Bool) := (Finset.range (N + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
  have hlen : ∀ l : List ℕ, (enc l).length = l.sum + l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [enc, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, List.sum_cons] at ih ⊢
      omega
  have hsep : ∀ (a b : ℕ) (u v : List Bool),
      List.replicate a true ++ false :: u = List.replicate b true ++ false :: v →
      a = b ∧ u = v := by
    intro a
    induction a with
    | zero =>
      intro b u v e
      cases b with
      | zero => simpa using e
      | succ b => simp [List.replicate_succ] at e
    | succ a ih =>
      intro b u v e
      cases b with
      | zero => simp [List.replicate_succ] at e
      | succ b =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at e
        obtain ⟨e1, e2⟩ := ih b u v e
        exact ⟨congrArg _ e1, e2⟩
  have hinj : Function.Injective enc := by
    intro l
    induction l with
    | nil =>
      intro l' e
      cases l' with
      | nil => rfl
      | cons b l' =>
        have := congrArg List.length e
        rw [hlen, hlen] at this
        simp at this
    | cons a l ih =>
      intro l' e
      cases l' with
      | nil =>
        have := congrArg List.length e
        rw [hlen, hlen] at this
        simp at this
      | cons b l' =>
        simp only [enc, List.flatMap_cons, List.append_assoc, List.singleton_append] at e
        obtain ⟨e1, e2⟩ := hsep _ _ _ _ e
        rw [e1, ih e2]
  have hsum : ∀ M : ℕ, ∑ k ∈ Finset.range M, 2 ^ k ≤ 2 ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hG : G.card ≤ 2 ^ (N + 1) := by
    refine le_trans Finset.card_biUnion_le (le_trans ?_ (hsum (N + 1)))
    exact Finset.sum_le_sum fun k _ => Finset.card_image_le.trans (by simp)
  refine le_trans (Finset.card_le_card_of_injOn enc (fun l hl => ?_) hinj.injOn) hG
  refine Finset.mem_biUnion.mpr ⟨(enc l).length, ?_, ?_⟩
  · rw [Finset.mem_range, hlen]
    have := h l hl
    omega
  · exact Finset.mem_image.mpr ⟨(enc l).get, Finset.mem_univ _, List.ofFn_get _⟩

private theorem flatMap_blocks {α β : Type*} (l : List α) (f g : α → List β)
    (hlen : ∀ a ∈ l, (f a).length = (g a).length) (h : l.flatMap f = l.flatMap g) :
    ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (hlen b List.mem_cons_self)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact ih (fun a ha => hlen a (List.mem_cons_of_mem _ ha)) h2 a ha

/-- Two increasing interleavings with the same pattern of classes coincide. -/
private theorem eq_of_pattern {α : Type*} (g : α → ℕ) (ind : α → ℕ) :
    ∀ F F' : List α, F.map g = F'.map g → (∀ x, x ∈ F ↔ x ∈ F') →
      F.Pairwise (fun a b => g a = g b → ind a < ind b) →
      F'.Pairwise (fun a b => g a = g b → ind a < ind b) → F = F' := by
  intro F
  induction F with
  | nil =>
    intro F' hm _ _ _
    cases F' with
    | nil => rfl
    | cons b F' => simp at hm
  | cons a F ih =>
    intro F' hm hmem hp hp'
    cases F' with
    | nil => simp at hm
    | cons b F' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at hm
      rw [List.pairwise_cons] at hp hp'
      have hab : a = b := by
        by_contra hne
        have ha : a ∈ F' := (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
        have hb : b ∈ F :=
          (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
        have h1 := hp.1 b hb hm.1
        have h2 := hp'.1 a ha hm.1.symm
        omega
      subst hab
      congr 1
      refine ih F' hm.2 (fun x => ?_) hp.2 hp'.2
      have hx : x ∈ F → x ≠ a := by
        rintro h rfl
        exact lt_irrefl _ (hp.1 x h rfl)
      have hx' : x ∈ F' → x ≠ a := by
        rintro h rfl
        exact lt_irrefl _ (hp'.1 x h rfl)
      constructor
      · intro h
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem _ h))).resolve_left (hx h)
      · intro h
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem _ h))).resolve_left (hx' h)

variable {X Y B J : Type} [Fintype J] [LinearOrder J] [DecidableEq B] {block : X → B}
  {obsBlock : Y → B} {n : ℕ} (rules : J → MoveRule X Y B block obsBlock n) {t : ℕ}

/-- The labels of a record. -/
def labelSet (q : Request (J := J) t) : Finset J := Finset.univ.image fun i => (q i).1

/-- The number of entries of a record at a label. -/
def mult (q : Request (J := J) t) (l : J) : ℕ :=
  (List.ofFn q).countP fun x => x.1 = l

/-- An upper bound for the attempt indices at a label. -/
noncomputable def width (q : Request (J := J) t) (l : J) : ℕ :=
  mult q l + ∑ k ∈ (labelSet q).filter (fun k => l ∈ neighbours rules k), mult q k

/-- The records which come from a word. -/
structure Realisable (q : Request (J := J) t) : Prop where
  index : ∀ x ∈ List.ofFn q, 1 ≤ x.2 ∧ x.2 ≤ width rules q x.1
  increasing : (List.ofFn q).Pairwise fun a b => a.1 = b.1 → a.2 < b.2

/-- The interleaving of the entries at two labels. -/
def pairList (q : Request (J := J) t) (l k : J) : List (J × ℕ) :=
  (List.ofFn q).filter fun x => x.1 = l ∨ x.1 = k

def pairWord (q : Request (J := J) t) (l k : J) : List ℕ :=
  (pairList q l k).map fun x => if x.1 = l then 1 else 0

def countCode (q : Request (J := J) t) : List ℕ :=
  ((labelSet q).sort (· ≤ ·)).map (mult q)

noncomputable def indexBlock (q : Request (J := J) t) (l : J) : List ℕ :=
  (List.range (width rules q l)).map fun v => if (l, v + 1) ∈ List.ofFn q then 1 else 0

noncomputable def indexCode (q : Request (J := J) t) : List ℕ :=
  ((labelSet q).sort (· ≤ ·)).flatMap (indexBlock rules q)

noncomputable def adjacentLabels (q : Request (J := J) t) (l : J) : Finset J := by
  classical
  exact (labelSet q).filter (squareAdjacent rules l)

noncomputable def pairCode (q : Request (J := J) t) : List ℕ :=
  ((labelSet q).sort (· ≤ ·)).flatMap fun l =>
    ((adjacentLabels rules q l).sort (· ≤ ·)).flatMap (pairWord q l)

noncomputable def code (q : Request (J := J) t) : Finset J × List ℕ :=
  (labelSet q, countCode q ++ indexCode rules q ++ pairCode rules q)

/-- Records with the same trace: the same moves, in the same order at adjacent labels. -/
structure SameTrace (q q' : Request (J := J) t) : Prop where
  mem : ∀ x, x ∈ List.ofFn q ↔ x ∈ List.ofFn q'
  order : ∀ l ∈ labelSet q, ∀ k ∈ labelSet q, squareAdjacent rules l k →
    pairList q l k = pairList q' l k

omit [Fintype J] in
private theorem label_mem {q : Request (J := J) t} {x : J × ℕ} (h : x ∈ List.ofFn q) :
    x.1 ∈ labelSet q := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

omit [Fintype J] in
private theorem mult_eq_zero {q : Request (J := J) t} {l : J} (h : l ∉ labelSet q) :
    mult q l = 0 := by
  rw [mult, List.countP_eq_zero]
  intro x hx
  have := label_mem hx
  simp only [decide_eq_true_eq]
  rintro rfl
  exact h this

omit [Fintype J] in
private theorem length_pairWord (q : Request (J := J) t) (l k : J) :
    (pairWord q l k).length = if l = k then mult q l else mult q l + mult q k := by
  simp only [pairWord, pairList, mult, List.length_map, ← List.countP_eq_length_filter]
  split_ifs with h
  · subst h
    simp only [or_self]
  · induction List.ofFn q with
    | nil => rfl
    | cons a L ih =>
      simp only [List.countP_cons, ih, decide_eq_true_eq]
      by_cases h1 : a.1 = l
      · have h2 : a.1 ≠ k := fun e => h (h1.symm.trans e)
        simp only [h1, true_or, ite_true, ite_eq_right h]
        omega
      · by_cases h2 : a.1 = k
        · simp only [h2, or_true, ite_true, ite_eq_right (Ne.symm h)]
          omega
        · simp only [h1, h2, or_self, ite_false]
          omega

theorem sameTrace_of_code {q q' : Request (J := J) t} (hq : Realisable rules q)
    (hq' : Realisable rules q') (h : code rules q = code rules q') :
    SameTrace rules q q' := by
  obtain ⟨hS, hL⟩ := Prod.ext_iff.mp h
  change labelSet q = labelSet q' at hS
  change countCode q ++ indexCode rules q ++ pairCode rules q =
    countCode q' ++ indexCode rules q' ++ pairCode rules q' at hL
  rw [List.append_assoc, List.append_assoc] at hL
  have hclen : (countCode q).length = (countCode q').length := by
    simp only [countCode, List.length_map, hS]
  obtain ⟨hc, hrest⟩ := List.append_inj hL hclen
  have hm : ∀ l, mult q l = mult q' l := by
    intro l
    by_cases hl : l ∈ labelSet q
    · rw [countCode, countCode, ← hS] at hc
      exact List.map_inj_left.mp hc l ((Finset.mem_sort _).mpr hl)
    · rw [mult_eq_zero hl, mult_eq_zero (hS ▸ hl)]
  have hw : ∀ l, width rules q l = width rules q' l := by
    intro l
    simp only [width, hm, hS]
  have hblock : ∀ l, (indexBlock rules q l).length = (indexBlock rules q' l).length := by
    intro l
    simp only [indexBlock, List.length_map, hw]
  have hilen : (indexCode rules q).length = (indexCode rules q').length := by
    simp only [indexCode, List.length_flatMap, hS, hblock]
  obtain ⟨hi, hp⟩ := List.append_inj hrest hilen
  have hib : ∀ l ∈ labelSet q, indexBlock rules q l = indexBlock rules q' l := by
    intro l hl
    rw [indexCode, indexCode, ← hS] at hi
    exact flatMap_blocks _ _ _ (fun a _ => hblock a) hi l ((Finset.mem_sort _).mpr hl)
  have hmem : ∀ x, x ∈ List.ofFn q ↔ x ∈ List.ofFn q' := by
    have key : ∀ x : J × ℕ, x.1 ∈ labelSet q → 1 ≤ x.2 → x.2 ≤ width rules q x.1 →
        (x ∈ List.ofFn q ↔ x ∈ List.ofFn q') := by
      intro x hx h1 h2
      have e := hib x.1 hx
      rw [indexBlock, indexBlock, ← hw] at e
      have e' := List.map_inj_left.mp e (x.2 - 1) (List.mem_range.mpr (by omega))
      have ex : (x.1, x.2 - 1 + 1) = x := Prod.ext rfl (by simp only; omega)
      rw [ex] at e'
      by_cases a : x ∈ List.ofFn q <;> by_cases b : x ∈ List.ofFn q' <;> simp_all
    intro x
    constructor
    · intro hx
      have hb := hq.index x hx
      exact (key x (label_mem hx) hb.1 hb.2).mp hx
    · intro hx
      have hb := hq'.index x hx
      exact (key x (hS ▸ label_mem hx) hb.1 (hw x.1 ▸ hb.2)).mpr hx
  refine ⟨hmem, fun l hl k hk hadj => ?_⟩
  have hadjS : ∀ a, adjacentLabels rules q a = adjacentLabels rules q' a := by
    intro a
    simp only [adjacentLabels, hS]
  have hwlen : ∀ a b, (pairWord q a b).length = (pairWord q' a b).length := by
    intro a b
    simp only [length_pairWord, hm]
  rw [pairCode, pairCode, ← hS] at hp
  have h1 := flatMap_blocks _ _ _ (fun a _ => by
    simp only [List.length_flatMap, hadjS, hwlen]) hp l ((Finset.mem_sort _).mpr hl)
  rw [← hadjS] at h1
  have hkadj : k ∈ adjacentLabels rules q l := by
    classical
    exact Finset.mem_filter.mpr ⟨hk, hadj⟩
  have h2 := flatMap_blocks _ _ _ (fun a _ => hwlen l a) h1 k ((Finset.mem_sort _).mpr hkadj)
  have hg : ∀ (p : Request (J := J) t), Realisable rules p →
      (pairList p l k).Pairwise (fun a b =>
        (if a.1 = l then 1 else 0) = (if b.1 = l then 1 else 0) → a.2 < b.2) := by
    intro p hp
    have hsub := hp.increasing.filter fun x => x.1 = l ∨ x.1 = k
    refine hsub.imp_of_mem fun {a b} ha hb hab e => hab ?_
    have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    by_cases c : a.1 = l <;> by_cases d : b.1 = l <;> simp_all
  refine eq_of_pattern (fun x : J × ℕ => if x.1 = l then 1 else 0) Prod.snd _ _ h2
    (fun x => ?_) (hg q hq) (hg q' hq')
  simp only [pairList, List.mem_filter, hmem]

omit [Fintype J] in
private theorem sum_mult (q : Request (J := J) t) : ∑ l ∈ labelSet q, mult q l = t := by
  have h : ∀ l, mult q l = (Finset.univ.filter fun i => (q i).1 = l).card := by
    intro l
    have e : (Finset.univ.filter fun i => (q i).1 = l).card =
        ((List.finRange t).filter fun i => (q i).1 = l).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange t).filter _)]
      congr 1
      ext i
      simp
    rw [e, mult, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
    rfl
  simp only [h]
  have := Finset.card_eq_sum_card_image (fun i => (q i).1) (Finset.univ : Finset (Fin t))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

omit [Fintype J] [LinearOrder J] in
private theorem sum_adjacent (S : Finset J) (r : J → J → Prop) [DecidableRel r] (m : J → ℕ)
    (Δ : ℕ) (hΔ : ∀ k ∈ S, (S.filter fun l => r l k).card ≤ Δ) :
    ∑ l ∈ S, ∑ k ∈ S.filter (fun k => r l k), m k ≤ Δ * ∑ k ∈ S, m k := by
  have e : ∑ l ∈ S, ∑ k ∈ S.filter (fun k => r l k), m k =
      ∑ k ∈ S, (S.filter fun l => r l k).card * m k := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [e, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ (hΔ k hk)

private theorem sum_le_length (L : List ℕ) (h : ∀ a ∈ L, a ≤ 1) : L.sum ≤ L.length := by
  have := List.sum_le_length_nsmul L 1 h
  simpa using this

variable {rules}

private theorem squareAdjacent_symm {a b : J} (h : squareAdjacent rules a b) :
    squareAdjacent rules b a := by
  unfold squareAdjacent at h ⊢
  rwa [Finset.inter_comm]

private theorem squareAdjacent_of_neighbour {a b : J} (h : b ∈ neighbours rules a) :
    squareAdjacent rules a b := by
  refine ⟨b, Finset.mem_inter.mpr ⟨h, ?_⟩⟩
  classical
  exact Finset.mem_insert_self _ _

/-- The size of the list part of a code. -/
private theorem code_size {Δ : ℕ} (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ a, ∀ T : Finset J, (∀ b ∈ T, squareAdjacent rules a b) → T.card ≤ Δ)
    (q : Request (J := J) t) :
    (code rules q).2.sum + (code rules q).2.length ≤ 10 * Δ * t := by
  classical
  let S := labelSet q
  have hS : S.card ≤ t := Finset.card_image_le.trans (by simp)
  have hm : ∑ l ∈ S, mult q l = t := sum_mult q
  have hsort : ∀ (T : Finset J) (f : J → ℕ),
      ((T.sort (· ≤ ·)).map f).sum = ∑ x ∈ T, f x := by
    intro T f
    rw [← List.sum_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hcl : (countCode q).length ≤ t := by
    simpa [countCode, S] using hS
  have hcs : (countCode q).sum = t := by
    rw [countCode, hsort]
    exact hm
  have hil : (indexCode rules q).length ≤ t + Δ * t := by
    have e : (indexCode rules q).length = ∑ l ∈ S, width rules q l := by
      rw [indexCode, List.length_flatMap, hsort]
      simp [indexBlock, S]
    rw [e]
    simp only [width]
    rw [Finset.sum_add_distrib, hm]
    have h2 := sum_adjacent S (fun l k => l ∈ neighbours rules k) (mult q) Δ fun k _ =>
      hΔ k _ fun b hb => squareAdjacent_of_neighbour (Finset.mem_filter.mp hb).2
    rw [hm] at h2
    exact Nat.add_le_add_left h2 _
  have his : (indexCode rules q).sum ≤ (indexCode rules q).length := by
    refine sum_le_length _ fun a ha => ?_
    obtain ⟨l, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    split_ifs <;> omega
  have hpl : (pairCode rules q).length ≤ 2 * (Δ * t) := by
    have e : (pairCode rules q).length =
        ∑ l ∈ S, ∑ k ∈ adjacentLabels rules q l, (pairWord q l k).length := by
      rw [pairCode, List.length_flatMap, hsort]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [List.length_flatMap, hsort]
    have e2 : ∀ l, adjacentLabels rules q l = S.filter (squareAdjacent rules l) := by
      intro l
      unfold adjacentLabels
      congr
    rw [e]
    have h1 : ∑ l ∈ S, ∑ k ∈ adjacentLabels rules q l, (pairWord q l k).length ≤
        ∑ l ∈ S, ∑ k ∈ S.filter (squareAdjacent rules l), (mult q l + mult q k) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [e2]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [length_pairWord]
      split_ifs <;> omega
    refine h1.trans ?_
    simp only [Finset.sum_add_distrib]
    have h2 : ∑ l ∈ S, ∑ _k ∈ S.filter (squareAdjacent rules l), mult q l ≤ Δ * t := by
      refine le_trans ?_ (le_of_eq (congrArg (Δ * ·) hm))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hΔ l _ fun b hb => (Finset.mem_filter.mp hb).2)
    have h3 : ∑ l ∈ S, ∑ k ∈ S.filter (squareAdjacent rules l), mult q k ≤ Δ * t := by
      refine le_trans (sum_adjacent S (squareAdjacent rules) (mult q) Δ fun k _ =>
        hΔ k _ fun b hb => ?_) (le_of_eq (congrArg (Δ * ·) hm))
      exact squareAdjacent_symm (Finset.mem_filter.mp hb).2
    exact le_trans (Nat.add_le_add h2 h3) (two_mul _).ge
  have hps : (pairCode rules q).sum ≤ (pairCode rules q).length := by
    refine sum_le_length _ fun a ha => ?_
    obtain ⟨l, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨k, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    split_ifs <;> omega
  have htΔ : t ≤ Δ * t := Nat.le_mul_of_pos_left t hΔ1
  have e10 : 10 * Δ * t = 10 * (Δ * t) := by ring
  change (countCode q ++ indexCode rules q ++ pairCode rules q).sum +
    (countCode q ++ indexCode rules q ++ pairCode rules q).length ≤ _
  simp only [List.sum_append, List.length_append]
  omega

/-- The label graph of the adjacency. -/
private def labelGraph (rules : J → MoveRule X Y B block obsBlock n) : SimpleGraph J :=
  SimpleGraph.fromRel (squareAdjacent rules)

/-- The number of traces of records whose labels lie in small connected sets. -/
theorem card_code_le {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (ht : 1 ≤ t) (j : J)
    (hΔ : ∀ a, ∀ T : Finset J, (∀ b ∈ T, squareAdjacent rules a b) → T.card ≤ Δ)
    (Q : Finset (Request (J := J) t))
    (hQ : ∀ q ∈ Q, ∃ T : Finset J, labelSet q ⊆ T ∧ j ∈ T ∧ T.card ≤ 2 * t ∧
      ((SimpleGraph.fromRel (squareAdjacent rules)).induce (T : Set J)).Connected) :
    (Q.image (code rules)).card ≤ 2 ^ (19 * Δ * t) := by
  classical
  let G := labelGraph rules
  have hdeg : ∀ x, G.degree x ≤ Δ := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine hΔ x _ fun b hb => ?_
    rw [SimpleGraph.mem_neighborFinset] at hb
    rcases hb.2 with h | h
    · exact h
    · exact squareAdjacent_symm h
  have hA : ∀ m, ∃ A : Finset (Finset J),
      (∀ D, D ∈ A ↔ D.card = m ∧ ¬ Disjoint D {j} ∧ (G.induce (D : Set J)).Connected) ∧
      A.card ≤ ({j} : Finset J).card * Δ ^ (2 * (m - 1)) :=
    fun m => Bg.TourCount.proof G Δ hdeg {j} m
  choose A hmemA hcardA using hA
  let T := (Finset.Icc 1 (2 * t)).biUnion A
  let P := T.biUnion Finset.powerset
  let L := Q.image fun q => (code rules q).2
  have hsub : Q.image (code rules) ⊆ P ×ˢ L := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨D, h1, h2, h3, h4⟩ := hQ q hq
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
    refine Finset.mem_biUnion.mpr ⟨D, ?_, Finset.mem_powerset.mpr h1⟩
    refine Finset.mem_biUnion.mpr ⟨D.card, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨j, h2⟩, h3⟩
    · refine (hmemA _ _).mpr ⟨rfl, ?_, h4⟩
      exact Finset.not_disjoint_iff.mpr ⟨j, h2, Finset.mem_singleton_self _⟩
  have hTcard : T.card ≤ 2 * t * Δ ^ (4 * t) := by
    refine Finset.card_biUnion_le.trans ?_
    have : ∀ m ∈ Finset.Icc 1 (2 * t), (A m).card ≤ Δ ^ (4 * t) := by
      intro m hm
      have := hcardA m
      rw [Finset.card_singleton, one_mul] at this
      refine this.trans (Nat.pow_le_pow_right hΔ1 ?_)
      have := (Finset.mem_Icc.mp hm).2
      omega
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp
  have hPcard : P.card ≤ T.card * 4 ^ t := by
    refine Finset.card_biUnion_le.trans ?_
    have : ∀ D ∈ T, D.powerset.card ≤ 4 ^ t := by
      intro D hD
      obtain ⟨m, hm, hDm⟩ := Finset.mem_biUnion.mp hD
      have e := ((hmemA _ _).mp hDm).1
      rw [Finset.card_powerset, show (4 : ℕ) ^ t = 2 ^ (2 * t) by rw [pow_mul]; norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (e ▸ (Finset.mem_Icc.mp hm).2)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp
  have hLcard : L.card ≤ 2 ^ (10 * Δ * t + 1) := by
    refine card_natLists_le L _ fun l hl => ?_
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hl
    exact code_size hΔ1 hΔ q
  have h2t : 2 * t ≤ 2 ^ (2 * t) := Nat.lt_two_pow_self.le
  have hΔp : Δ ^ (4 * t) ≤ 2 ^ (4 * (Δ * t)) := by
    have : Δ ≤ 2 ^ Δ := Nat.lt_two_pow_self.le
    refine (Nat.pow_le_pow_left this _).trans ?_
    rw [← pow_mul]
    exact le_of_eq (by ring_nf)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  refine (Nat.mul_le_mul (hPcard.trans (Nat.mul_le_mul_right _ hTcard)) hLcard).trans ?_
  have h4 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  rw [h4]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h2t hΔp))).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have htΔ : t ≤ Δ * t := Nat.le_mul_of_pos_left t hΔ1
  have e19 : 19 * Δ * t = 19 * (Δ * t) := by ring
  have e10 : 10 * Δ * t = 10 * (Δ * t) := by ring
  omega

end SigmaModel.HistoryPrefixEndpoints
