module

public import SigmaModel.Statements.Exp.Log

/-!
# Low-order regrouping with finite retained labels

LowWindowRetainedBound, L2012–L2024. Adapted from this project's
`SigmaModel/Proofs/Exp/LowOrder/Proof.lean`: only labels of order below six
need be finite. This matters on the plane because old-cover labels can
have arbitrary assigned-bond sets even at fixed support.
-/

public section

namespace SigmaModel
open Bg.Polymer Finset

namespace WindowRetained.LowOrder

open scoped Classical

private theorem ursell_one (G : SimpleGraph (Fin 1)) : ursell G = 1 := by
  classical
  have hG : G = ⊥ := by
    apply SimpleGraph.ext
    funext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    simp
  subst G
  simp [ursell, SimpleGraph.edgeFinset, Fin.eq_zero, Relation.ReflTransGen.refl]

private theorem edge_two (G : SimpleGraph (Fin 2)) (e : Sym2 (Fin 2))
    (he : e ∈ G.edgeSet) : e = s(0, 1) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    fin_cases a <;> fin_cases b
    · exact (G.irrefl he).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (G.irrefl he).elim

private theorem ursell_two (G : SimpleGraph (Fin 2)) :
    ursell G = if G.Adj 0 1 then -1 else 0 := by
  classical
  unfold ursell
  have hconn (E : Finset (Sym2 (Fin 2)))
      (hE : ∀ x ∈ E, x ∈ G.edgeSet) :
      (∀ x y, Relation.ReflTransGen (fun a b => s(a, b) ∈ E) x y) ↔
        E = {s(0, 1)} := by
    constructor
    · intro h
      obtain h01 | ⟨c, hc, _⟩ := (h 0 1).cases_head
      · omega
      · have he : s(0, c) = s(0, 1) := edge_two G _ (hE _ hc)
        rw [he] at hc
        ext e
        simp only [mem_singleton]
        exact ⟨fun hm => edge_two G _ (hE _ hm), fun hm => hm ▸ hc⟩
    · rintro rfl x y
      fin_cases x <;> fin_cases y
      · exact .refl
      · exact .single (by simp)
      · exact .single (by simp [Sym2.eq_swap])
      · exact .refl
  by_cases h : G.Adj 0 1
  · simp only [h, ite_true]
    calc
      _ = (-1 : ℤ) ^ ({s(0, 1)} : Finset (Sym2 (Fin 2))).card := by
        apply sum_eq_single
        · intro E hE hn
          simp only [mem_filter, mem_powerset] at hE
          exact (hn ((hconn E
            (fun x hx => SimpleGraph.mem_edgeFinset.mp (hE.1 hx))).mp hE.2)).elim
        · intro hn
          exfalso
          apply hn
          simp only [mem_filter, mem_powerset]
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [mem_singleton] at hx
            subst x
            simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using h
          · intro x y
            fin_cases x <;> fin_cases y
            · exact .refl
            · exact .single (by simp)
            · exact .single (by simp [Sym2.eq_swap])
            · exact .refl
      _ = -1 := by simp
  · simp only [h, ite_false]
    apply sum_eq_zero
    intro E hE
    simp only [mem_filter, mem_powerset] at hE
    have he := (hconn E (fun x hx => SimpleGraph.mem_edgeFinset.mp (hE.1 hx))).mp hE.2
    subst E
    apply (h _).elim
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using
      hE.1 (mem_singleton_self _)

private theorem connected_pair_overlap {Λ G : Type} (supp : Λ → Finset G)
    {a b : Λ} (hab : a ≠ b) (hc : connected supp {a, b}) :
    ¬ Disjoint (supp a) (supp b) := by
  intro hd
  let x : ({a, b} : Finset Λ) := ⟨a, by simp⟩
  let y : ({a, b} : Finset Λ) := ⟨b, by simp⟩
  have hrec := hc.preconnected x y
  have hbot : (overlapGraph supp).induce (↑({a, b} : Finset Λ) : Set Λ) = ⊥ := by
    apply SimpleGraph.ext
    funext u v
    apply propext
    simp only [SimpleGraph.induce_adj, overlapGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.bot_adj, iff_false]
    intro h
    have hu : (u : Λ) = a ∨ (u : Λ) = b := by simpa using u.property
    have hv : (v : Λ) = a ∨ (v : Λ) = b := by simpa using v.property
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact h.1 (hu.trans hv.symm)
    · simpa [hu, hv, hd, disjoint_comm.mp hd] using h.2
    · simpa [hu, hv, hd, disjoint_comm.mp hd] using h.2
    · exact h.1 (hu.trans hv.symm)
  rw [hbot, SimpleGraph.reachable_bot] at hrec
  exact hab (congrArg Subtype.val hrec)

private def oneTuple {Λ : Type} (C : Finset Λ) : Tuple (Finset Λ) :=
  ⟨0, fun _ => C⟩

private noncomputable def twoTuple {Λ : Type} (a b : Λ) : Tuple (Finset Λ) :=
  ⟨1, fun i => if i = 0 then {a} else {b}⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
  (S : Selections 𝕜 n G Λ) (T : Periods G)
  (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n)

private noncomputable def lowTerm (c : Tuple (Finset Λ)) : 𝕜 :=
  S.smoothSummand T (fun c => S.tupleOrder c < 6) o P E c V

private theorem oneTuple_term (C : Finset Λ) :
    lowTerm S T o P E V (oneTuple C) =
      if (∑ l ∈ C, S.order l) < 6 ∧ S.IsBase C ∧ S.support C = P ∧ S.graph T C = E
      then (((∑ l ∈ C, S.anchor l o) / (C.card : ℝ) : ℝ) : 𝕜) * S.weight C V else 0 := by
  classical
  have ho : S.tupleOrder (oneTuple C) = ∑ l ∈ C, S.order l := by
    change (∑ _ : Fin 1, ∑ l ∈ C, S.order l) = _
    simp
  have hs : S.tupleSupp (oneTuple C) = S.support C := by
    change (Finset.univ : Finset (Fin 1)).biUnion (fun _ => S.support C) = _
    simp
  have hg : S.tupleGraphOf T (oneTuple C) = S.graph T C := by
    change (Finset.univ : Finset (Fin 1)).biUnion (fun _ => S.graph T C) = _
    simp
  have ha : S.tupleAnchor (oneTuple C) o = (∑ l ∈ C, S.anchor l o) / C.card := by
    change (∑ _ : Fin 1, ∑ l ∈ C, S.anchor l o) / ∑ _ : Fin 1, (C.card : ℝ) = _
    simp
  have hw : S.tupleWeight (oneTuple C) V = S.weight C V := by
    change (((((1 : ℕ).factorial : ℝ)⁻¹ * ursell (tupleGraph S.support (oneTuple C))) :
      ℝ) : 𝕜) * (∏ _ : Fin 1, S.weight C V) = _
    have hu : ursell (tupleGraph S.support (oneTuple C)) = 1 := ursell_one _
    simp [hu]
  have hb : (∀ i, S.IsBase ((oneTuple C).2 i)) ↔ S.IsBase C := by
    change (∀ _ : Fin 1, S.IsBase C) ↔ _
    simp
  simp only [lowTerm, Selections.smoothSummand, ho, hs, hg, ha, hw, hb, and_comm,
    and_left_comm]

omit [AddCommGroup G] in
private theorem support_single (a : Λ) : S.support {a} = S.supp a := by
  simp [Selections.support, supportUnion]

private theorem graph_single (a : Λ) : S.graph T {a} = T.bondsIn (S.supp a) := by
  simp [Selections.graph]

omit [AddCommGroup G] in
private theorem twoTuple_ursell (a b : Λ) : ursell (tupleGraph S.support (twoTuple a b)) =
    if Disjoint (S.supp a) (S.supp b) then 0 else -1 := by
  classical
  refine (ursell_two _).trans ?_
  have h : (tupleGraph S.support (twoTuple a b)).Adj 0 1 ↔
      ¬ Disjoint (S.supp a) (S.supp b) := by
    change (SimpleGraph.fromRel (fun x y : Fin 2 =>
      ¬ Disjoint (S.support (if x = 0 then {a} else {b}))
        (S.support (if y = 0 then {a} else {b})))).Adj 0 1 ↔ _
    simp [SimpleGraph.fromRel_adj, support_single, disjoint_comm]
  by_cases hd : Disjoint (S.supp a) (S.supp b)
  · have hn : ¬ (tupleGraph S.support (twoTuple a b)).Adj 0 1 := fun ha => h.mp ha hd
    exact (ite_eq_right hn).trans (ite_eq_left hd).symm
  · have hp : (tupleGraph S.support (twoTuple a b)).Adj 0 1 := h.mpr hd
    exact (ite_eq_left hp).trans (ite_eq_right hd).symm

omit [AddCommGroup G] in
private theorem twoTuple_weight (a b : Λ) : S.tupleWeight (twoTuple a b) V =
    if Disjoint (S.supp a) (S.supp b) then 0 else
      -(2 : 𝕜)⁻¹ * (S.weight {a} V * S.weight {b} V) := by
  classical
  change (((((2 : ℕ).factorial : ℝ)⁻¹ * ursell (tupleGraph S.support (twoTuple a b))) :
    ℝ) : 𝕜) * (∏ i : Fin 2, S.weight (if i = 0 then {a} else {b}) V) = _
  rw [twoTuple_ursell S a b]
  by_cases hd : Disjoint (S.supp a) (S.supp b) <;>
    norm_num [hd, Fin.prod_univ_two, Nat.factorial, map_ofNat]

private theorem twoTuple_term (a b : Λ) :
    lowTerm S T o P E V (twoTuple a b) =
      if S.order a + S.order b < 6 ∧ S.supp a ∪ S.supp b = P ∧
          T.bondsIn (S.supp a) ∪ T.bondsIn (S.supp b) = E ∧
          ¬ Disjoint (S.supp a) (S.supp b) ∧ S.IsBase {a} ∧ S.IsBase {b} then
        -(2 : 𝕜)⁻¹ * (((S.anchor a o + S.anchor b o) / 2 : ℝ) : 𝕜) *
          (S.weight {a} V * S.weight {b} V)
      else 0 := by
  classical
  have ho : S.tupleOrder (twoTuple a b) = S.order a + S.order b := by
    change (∑ i : Fin 2, ∑ l ∈ (if i = 0 then {a} else {b}), S.order l) = _
    simp [Fin.sum_univ_two]
  have hs : S.tupleSupp (twoTuple a b) = S.supp a ∪ S.supp b := by
    change (Finset.univ : Finset (Fin 2)).biUnion
      (fun i => S.support (if i = 0 then {a} else {b})) = _
    simp [Finset.univ_fin2, support_single]
  have hg : S.tupleGraphOf T (twoTuple a b) =
      T.bondsIn (S.supp a) ∪ T.bondsIn (S.supp b) := by
    change (Finset.univ : Finset (Fin 2)).biUnion
      (fun i => S.graph T (if i = 0 then {a} else {b})) = _
    simp [Finset.univ_fin2, graph_single]
  have ha : S.tupleAnchor (twoTuple a b) o = (S.anchor a o + S.anchor b o) / 2 := by
    change (∑ i : Fin 2, ∑ l ∈ (if i = 0 then {a} else {b}), S.anchor l o) /
      ∑ i : Fin 2, ((if i = 0 then {a} else {b} : Finset Λ).card : ℝ) = _
    simp [Fin.sum_univ_two]
    norm_num
  have hb : (∀ i, S.IsBase ((twoTuple a b).2 i)) ↔ S.IsBase {a} ∧ S.IsBase {b} := by
    change (∀ i : Fin 2, S.IsBase (if i = 0 then {a} else {b})) ↔ _
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
    · rintro ⟨h₀, h₁⟩ i
      fin_cases i <;> simpa
  simp only [lowTerm, Selections.smoothSummand, ho, hs, hg, ha, twoTuple_weight S V, hb]
  by_cases hd : Disjoint (S.supp a) (S.supp b) <;>
    simp [hd, and_comm, and_left_comm, and_assoc, mul_left_comm, mul_comm, mul_assoc]

omit [AddCommGroup G] in
private theorem base_card_pos {C : Finset Λ} (hc : S.IsBase C) : 0 < C.card := by
  obtain ⟨⟨l, hl⟩⟩ := hc.1.nonempty
  exact card_pos.mpr ⟨l, hl⟩

omit [AddCommGroup G] in
private theorem card_order (horder : ∀ l, 2 ≤ S.order l) (C : Finset Λ) :
    2 * C.card ≤ ∑ l ∈ C, S.order l := by
  calc
    2 * C.card = ∑ _ ∈ C, (2 : ℕ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun l _ => horder l

omit [AddCommGroup G] in
private theorem label_mem_of_key {c : Tuple (Finset Λ)} (hp : S.tupleSupp c = P)
    {i : Fin (c.1 + 1)} {l : Λ} (hl : l ∈ c.2 i) : S.supp l ⊆ P := by
  rw [← hp]
  exact (subset_biUnion_of_mem S.supp hl).trans
    (subset_biUnion_of_mem (fun j => S.support (c.2 j)) (mem_univ i))

private theorem lowTerm_shape (horder : ∀ l, 2 ≤ S.order l)
    {c : Tuple (Finset Λ)} (hc : lowTerm S T o P E V c ≠ 0) :
    (∃ C, (∀ l ∈ C, S.order l < 6 ∧ S.supp l ⊆ P) ∧ c = oneTuple C) ∨
      ∃ a b, (S.order a < 6 ∧ S.supp a ⊆ P) ∧
        (S.order b < 6 ∧ S.supp b ⊆ P) ∧ c = twoTuple a b := by
  have hg : (∀ i, S.IsBase (c.2 i)) ∧ S.tupleOrder c < 6 ∧ S.tupleSupp c = P ∧
      S.tupleGraphOf T c = E := by
    by_contra hh
    apply hc
    simp [lowTerm, Selections.smoothSummand, hh]
  have hn : ∀ i, 0 < (c.2 i).card := fun i => base_card_pos S (hg.1 i)
  have hl : ∀ i, 2 ≤ ∑ l ∈ c.2 i, S.order l := fun i =>
    (show 2 ≤ 2 * (c.2 i).card by have := hn i; omega).trans (card_order S horder _)
  have hj : 2 * (c.1 + 1) ≤ S.tupleOrder c := by
    calc
      _ = ∑ _ : Fin (c.1 + 1), (2 : ℕ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => hl i
  have hlabel (i : Fin (c.1 + 1)) (l : Λ) (hl : l ∈ c.2 i) :
      S.order l < 6 ∧ S.supp l ⊆ P := by
    refine ⟨?_, label_mem_of_key S P hg.2.2.1 hl⟩
    calc
      S.order l ≤ ∑ a ∈ c.2 i, S.order a :=
        single_le_sum (fun a _ => Nat.zero_le (S.order a)) hl
      _ ≤ S.tupleOrder c :=
        single_le_sum (fun j _ => Nat.zero_le (∑ a ∈ c.2 j, S.order a)) (mem_univ i)
      _ < 6 := hg.2.1
  obtain ⟨j, f⟩ := c
  have hsmall : j = 0 ∨ j = 1 := by
    have hh := hg.2.1
    change 2 * (j + 1) ≤ S.tupleOrder ⟨j, f⟩ at hj
    omega
  rcases hsmall with rfl | rfl
  · left
    refine ⟨f 0, fun l h => hlabel 0 l h, ?_⟩
    unfold oneTuple
    congr
    funext i
    rw [Fin.eq_zero i]
  · right
    have hord : (∑ l ∈ f 0, S.order l) + ∑ l ∈ f 1, S.order l < 6 := by
      have hh := hg.2.1
      change (∑ i : Fin 2, ∑ l ∈ f i, S.order l) < 6 at hh
      simpa only [Fin.sum_univ_two] using hh
    have h0 : (f 0).card = 1 := by
      have h := card_order S horder (f 0)
      have h' := hl 1
      have h'' := hn 0
      change 2 ≤ ∑ l ∈ f 1, S.order l at h'
      change 0 < (f 0).card at h''
      omega
    have h1 : (f 1).card = 1 := by
      have h := card_order S horder (f 1)
      have h' := hl 0
      have h'' := hn 1
      change 2 ≤ ∑ l ∈ f 0, S.order l at h'
      change 0 < (f 1).card at h''
      omega
    obtain ⟨a, ha⟩ := card_eq_one.mp h0
    obtain ⟨b, hb⟩ := card_eq_one.mp h1
    refine ⟨a, b, hlabel 0 a (by simp [ha]), hlabel 1 b (by simp [hb]), ?_⟩
    unfold twoTuple
    congr
    funext i
    fin_cases i <;> simp [ha, hb]

private theorem tuple_sum (L : Finset Λ) (horder : ∀ l, 2 ≤ S.order l)
    (hL : ∀ l, l ∈ L ↔ S.order l < 6 ∧ S.supp l ⊆ P) :
    (∑' c, lowTerm S T o P E V c) =
      (∑ C ∈ L.powerset, lowTerm S T o P E V (oneTuple C)) +
        ∑ p ∈ L ×ˢ L, lowTerm S T o P E V (twoTuple p.1 p.2) := by
  classical
  let A := L.powerset.image oneTuple
  let B := (L ×ˢ L).image (fun p => twoTuple p.1 p.2)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro c hc hd
    obtain ⟨C, _, rfl⟩ := mem_image.mp hc
    obtain ⟨p, _, hp⟩ := mem_image.mp hd
    have h := congrArg Sigma.fst hp
    change 1 = 0 at h
    omega
  rw [tsum_eq_sum (s := A ∪ B), sum_union hd]
  · congr 1
    · apply sum_image
      intro C _ D _ h
      have he := (Sigma.mk.inj_iff.mp h).2
      have he' : (fun _ : Fin 1 => C) = fun _ : Fin 1 => D := eq_of_heq he
      exact congrFun he' 0
    · apply sum_image
      intro p _ q _ h
      have he := (Sigma.mk.inj_iff.mp h).2
      have he' : (fun i : Fin 2 => if i = 0 then {p.1} else {p.2}) =
          (fun i : Fin 2 => if i = 0 then {q.1} else {q.2}) := eq_of_heq he
      have h0 := congrFun he' 0
      have h1 := congrFun he' 1
      exact Prod.ext (by simpa using h0) (by simpa using h1)
  · intro c hc
    by_contra hn
    apply hc
    rcases lowTerm_shape S T o P E V horder hn with ⟨C, hC, rfl⟩ |
      ⟨a, b, ha, hb, rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨C, mem_powerset.mpr
        (fun l hl => (hL l).mpr (hC l hl)), rfl⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(a, b), mem_product.mpr ⟨(hL a).mpr ha, (hL b).mpr hb⟩, rfl⟩)

private theorem pair_fiber_sum {A R : Type} [AddCommMonoid R] (L : Finset A)
    (F : Finset A → R) :
    (∑ p ∈ (L ×ˢ L).filter (fun p => p.1 ≠ p.2), F {p.1, p.2}) =
      ∑ C ∈ L.powerset.filter (fun C => C.card = 2), (F C + F C) := by
  classical
  let D := (L ×ˢ L).filter (fun p => p.1 ≠ p.2)
  let C := L.powerset.filter (fun C => C.card = 2)
  let g : A × A → Finset A := fun p => {p.1, p.2}
  have hg : ∀ p ∈ D, g p ∈ C := by
    intro p hp
    have hp' := mem_filter.mp hp
    have hp'' := mem_product.mp hp'.1
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, card_pair hp'.2⟩
    intro l hl
    simp only [g, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hp''.1
    · exact hp''.2
  change (∑ p ∈ D, F (g p)) = _
  rw [← sum_fiberwise_of_maps_to hg (fun p => F (g p))]
  apply sum_congr rfl
  intro B hB
  have hB' := mem_filter.mp hB
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hB'.2
  have hsub := mem_powerset.mp hB'.1
  have ha : a ∈ L := hsub (by simp)
  have hb : b ∈ L := hsub (by simp)
  have hf : D.filter (fun p => g p = {a, b}) = {(a, b), (b, a)} := by
    ext p
    rcases p with ⟨x, y⟩
    simp only [mem_filter, D, mem_product, g, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hxy⟩, he⟩
      have hx : x = a ∨ x = b := by
        have hx : x ∈ ({a, b} : Finset A) := he ▸ (by simp : x ∈ ({x, y} : Finset A))
        simpa using hx
      have hy : y = a ∨ y = b := by
        have hy : y ∈ ({a, b} : Finset A) := he ▸ (by simp : y ∈ ({x, y} : Finset A))
        simpa using hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hxy rfl).elim
    · rintro (he | he)
      · cases he
        exact ⟨⟨⟨ha, hb⟩, hab⟩, rfl⟩
      · cases he
        exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, by rw [Finset.pair_comm]⟩
  rw [hf, sum_pair (show (a, b) ≠ (b, a) from fun h => hab (congrArg Prod.fst h))]
  simp [g, Finset.pair_comm]

private theorem oneTuple_sum (L : Finset Λ) (horder : ∀ l, 2 ≤ S.order l) :
    (∑ C ∈ L.powerset, lowTerm S T o P E V (oneTuple C)) =
      (∑ l ∈ L, lowTerm S T o P E V (oneTuple {l})) +
      (2 : 𝕜)⁻¹ * ∑ p ∈ (L ×ˢ L).filter (fun p => p.1 ≠ p.2),
        lowTerm S T o P E V (oneTuple {p.1, p.2}) := by
  classical
  let A := L.powerset.filter (fun C => C.card = 1)
  let B := L.powerset.filter (fun C => C.card = 2)
  let F : Finset Λ → 𝕜 := fun C => lowTerm S T o P E V (oneTuple C)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro C ha hb
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    omega
  have hs : A ∪ B ⊆ L.powerset := by
    intro C hc
    rcases mem_union.mp hc with hc | hc
    · exact (mem_filter.mp hc).1
    · exact (mem_filter.mp hc).1
  have hzero : ∀ C ∈ L.powerset, C ∉ A ∪ B → F C = 0 := by
    intro C hC hn
    by_contra hz
    have hh : (∑ l ∈ C, S.order l) < 6 ∧ S.IsBase C ∧ S.support C = P ∧
        S.graph T C = E := by
      by_contra h
      exact hz (by simp [F, oneTuple_term, h])
    have h1 := base_card_pos S hh.2.1
    have h2 := card_order S horder C
    apply hn
    have hcard : C.card = 1 ∨ C.card = 2 := by omega
    rcases hcard with hc | hc
    · exact mem_union_left _ (mem_filter.mpr ⟨hC, hc⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hC, hc⟩)
  change (∑ C ∈ L.powerset, F C) = _
  rw [← sum_subset hs hzero, sum_union hd]
  congr 1
  · symm
    apply sum_bij (fun l _ => ({l} : Finset Λ))
    · intro l hl
      exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hl), card_singleton l⟩
    · intro a _ b _ h
      simpa using h
    · intro C hC
      obtain ⟨l, rfl⟩ := card_eq_one.mp (mem_filter.mp hC).2
      exact ⟨l, singleton_subset_iff.mp (mem_powerset.mp (mem_filter.mp hC).1), rfl⟩
    · intros
      rfl
  · change (∑ C ∈ B, F C) = (2 : 𝕜)⁻¹ *
        ∑ p ∈ (L ×ˢ L).filter (fun p => p.1 ≠ p.2), F {p.1, p.2}
    rw [pair_fiber_sum, sum_add_distrib]
    ring

private noncomputable def singleContribution (a : Λ) : 𝕜 :=
  if S.order a < 6 ∧ S.IsBase {a} ∧ S.supp a = P ∧ T.bondsIn (S.supp a) = E then
    (S.anchor a o : 𝕜) * S.weight {a} V else 0

private def pairGate (a b : Λ) : Prop :=
  S.order a + S.order b < 6 ∧ S.supp a ∪ S.supp b = P ∧
    T.bondsIn (S.supp a) ∪ T.bondsIn (S.supp b) = E ∧ ¬ Disjoint (S.supp a) (S.supp b)

private noncomputable def pairContribution (a b : Λ) : 𝕜 :=
  if pairGate S T P E a b then
    (((S.anchor a o + S.anchor b o) / 2 : ℝ) : 𝕜) *
      ((if a ≠ b ∧ S.IsBase {a, b} then S.weight {a, b} V else 0) -
        if S.IsBase {a} ∧ S.IsBase {b} then S.weight {a} V * S.weight {b} V else 0)
  else 0

private theorem single_term (a : Λ) :
    lowTerm S T o P E V (oneTuple {a}) = singleContribution S T o P E V a := by
  rw [oneTuple_term]
  simp [singleContribution, support_single, graph_single]

private theorem joint_term (a b : Λ) :
    (if a ≠ b then lowTerm S T o P E V (oneTuple {a, b}) else 0) =
      if pairGate S T P E a b then
        (((S.anchor a o + S.anchor b o) / 2 : ℝ) : 𝕜) *
          (if a ≠ b ∧ S.IsBase {a, b} then S.weight {a, b} V else 0)
      else 0 := by
  classical
  by_cases hab : a = b
  · simp [hab]
  · rw [ite_eq_left hab, oneTuple_term]
    have hs : S.support {a, b} = S.supp a ∪ S.supp b := by
      simp [Selections.support, supportUnion]
    have hg : S.graph T {a, b} = T.bondsIn (S.supp a) ∪ T.bondsIn (S.supp b) := by
      simp [Selections.graph]
    simp only [hs, hg, sum_pair hab, card_pair hab]
    by_cases hb : S.IsBase {a, b}
    · have hd := connected_pair_overlap S.supp hab hb.1
      simp [pairGate, hb, hd, hab]
    · simp [pairGate, hb]

private theorem pair_terms (a b : Λ) :
    (2 : 𝕜)⁻¹ * (if a ≠ b then lowTerm S T o P E V (oneTuple {a, b}) else 0) +
      lowTerm S T o P E V (twoTuple a b) = (2 : 𝕜)⁻¹ * pairContribution S T o P E V a b := by
  classical
  rw [joint_term, twoTuple_term]
  by_cases hg : pairGate S T P E a b
  · have hg' := hg
    unfold pairGate at hg'
    by_cases hb : S.IsBase {a} ∧ S.IsBase {b}
    · simp [pairContribution, hg, hg'.1, hg'.2.1, hg'.2.2.1, hg'.2.2.2, hb.1, hb.2]
      split_ifs <;> ring
    · simp [pairContribution, hg, hb]
  · have hn : ¬ (S.order a + S.order b < 6 ∧ S.supp a ∪ S.supp b = P ∧
        T.bondsIn (S.supp a) ∪ T.bondsIn (S.supp b) = E ∧
          ¬ Disjoint (S.supp a) (S.supp b) ∧ S.IsBase {a} ∧ S.IsBase {b}) :=
      fun h => hg ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp [pairContribution, hg, hn]

end WindowRetained.LowOrder

open Classical in
open WindowRetained.LowOrder in
/-- Below total order six the background logarithm consists of singles and ordered pair
covariances, with multiplicities as in L2012–L2024. -/
theorem WindowRetained.lowOrder_of_finite_retained
    {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
    (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ)
    (horder : ∀ l, 2 ≤ S.order l) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (V : Config G n) (hf : {l | S.order l < 6 ∧ S.supp l ⊆ P}.Finite)
    (hshort : ∀ f ∈ E, ‖T.diff V f‖ < 4 * u) :
    -S.lowOut T u o P E V =
      (∑' l, if S.order l < 6 ∧ S.IsBase {l} ∧ S.supp l = P ∧ T.bondsIn (S.supp l) = E then
        (S.anchor l o : 𝕜) * S.weight {l} V else 0) +
      2⁻¹ * ∑' p : Λ × Λ, if S.order p.1 + S.order p.2 < 6 ∧
          S.supp p.1 ∪ S.supp p.2 = P ∧
          T.bondsIn (S.supp p.1) ∪ T.bondsIn (S.supp p.2) = E ∧
            ¬ Disjoint (S.supp p.1) (S.supp p.2) then
        (((S.anchor p.1 o + S.anchor p.2 o) / 2 : ℝ) : 𝕜) *
          ((if p.1 ≠ p.2 ∧ S.IsBase {p.1, p.2} then S.weight {p.1, p.2} V else 0) -
            if S.IsBase {p.1} ∧ S.IsBase {p.2} then S.weight {p.1} V * S.weight {p.2} V else 0)
        else 0 := by
  classical
  let L : Finset Λ := hf.toFinset
  have hL : ∀ l, l ∈ L ↔ S.order l < 6 ∧ S.supp l ⊆ P := fun l => hf.mem_toFinset
  have hcore : -S.lowOut T u o P E V =
      (∑' a, singleContribution S T o P E V a) +
        (2 : 𝕜)⁻¹ * ∑' p : Λ × Λ, pairContribution S T o P E V p.1 p.2 := by
    have hlow : -S.lowOut T u o P E V = ∑' c, lowTerm S T o P E V c := by
      simp only [Selections.lowOut, Selections.smoothPart, lowTerm]
      split_ifs with h
      · exact neg_neg _
      · exact (h hshort).elim
    have hsingle : ∀ a ∉ L, singleContribution S T o P E V a = 0 := by
      intro a ha
      have hn : ¬ (S.order a < 6 ∧ S.IsBase {a} ∧ S.supp a = P ∧
          T.bondsIn (S.supp a) = E) := by
        intro h
        apply ha
        exact (hL a).mpr ⟨h.1, by rw [h.2.2.1]⟩
      simp [singleContribution, hn]
    have hpair : ∀ p ∉ L ×ˢ L, pairContribution S T o P E V p.1 p.2 = 0 := by
      intro p hp
      have hn : ¬ pairGate S T P E p.1 p.2 := by
        intro h
        apply hp
        have he := h.2.1
        have hsum := h.1
        apply mem_product.mpr
        refine ⟨(hL p.1).mpr ⟨by omega, ?_⟩, (hL p.2).mpr ⟨by omega, ?_⟩⟩
        · rw [← he]
          exact subset_union_left
        · rw [← he]
          exact subset_union_right
      simp [pairContribution, hn]
    rw [hlow, tuple_sum S T o P E V L horder hL, oneTuple_sum S T o P E V L horder,
      tsum_eq_sum hsingle, tsum_eq_sum hpair]
    simp only [single_term, sum_filter, add_assoc, mul_sum, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro p _
    exact pair_terms S T o P E V p.1 p.2
  rw [hcore]
  congr 1
  apply congrArg (fun x : 𝕜 => (2 : 𝕜)⁻¹ * x)
  apply tsum_congr
  intro p
  unfold pairContribution pairGate
  split_ifs <;> rfl

end SigmaModel
