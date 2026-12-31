module

public import SigmaModel.Defs.Compact.Grid

/-!
# Coordinate balls and walks (for `HistoryWordCount`, P2:L2023)

General facts: the graph distance on a square torus over coordinate balls, and the covering of a
connected finite set by a walk of twice its size, which counts the connected sets in a graph of
bounded degree.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.HistoryWordCount

/-! ### Distances -/

section Distance

variable {R : ℕ} [NeZero R]

theorem siteDist_le_of_mem_ball {x y : Site R R} {r : ℕ} (h : y ∈ ball x r) :
    siteDist x y ≤ 2 * r := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp h
  simp only [Finset.mem_product, Finset.mem_range] at hij
  have hcast : ∀ a : ℤ, (a : ZMod R).valMinAbs.natAbs ≤ a.natAbs := fun a =>
    ZMod.natAbs_min_of_le_div_two R _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  have h1 : ∀ (a : ZMod R) (i : ℕ), i < 2 * r + 1 →
      (a - (a - (r : ZMod R) + (i : ZMod R))).valMinAbs.natAbs ≤ r := by
    intro a i hi
    have e : a - (a - (r : ZMod R) + (i : ZMod R)) = (((r : ℤ) - i : ℤ) : ZMod R) := by
      push_cast
      ring
    rw [e]
    exact (hcast _).trans (by omega)
  have h2 := h1 x.1 i hij.1
  have h3 := h1 x.2 j hij.2
  change (x.1 - (x.1 - (r : ZMod R) + (i : ZMod R))).valMinAbs.natAbs +
    (x.2 - (x.2 - (r : ZMod R) + (j : ZMod R))).valMinAbs.natAbs ≤ 2 * r
  omega

theorem card_siteDist_le (x : Site R R) (r : ℕ) :
    (Finset.univ.filter fun y => siteDist x y ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  classical
  set T := Finset.Icc (-(r : ℤ)) r with hT
  have hsub : (Finset.univ.filter fun y => siteDist x y ≤ r) ⊆
      (T ×ˢ T).image fun a => (x.1 - (a.1 : ZMod R), x.2 - (a.2 : ZMod R)) := by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    unfold siteDist at h
    refine Finset.mem_image.mpr ⟨((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs), ?_, ?_⟩
    · simp only [hT, Finset.mem_product, Finset.mem_Icc]
      omega
    · rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, sub_sub_cancel, sub_sub_cancel]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have e : T.card = 2 * r + 1 := by
    rw [hT, Int.card_Icc]
    omega
  rw [Finset.card_product, e, sq]

end Distance

/-! ### Walks -/

section Walk

variable {J : Type*} [DecidableEq J]

/-- The walks of `m` steps from `a`, as lists of vertices. -/
@[expose] def walks (nbr : J → Finset J) : ℕ → J → Finset (List J)
  | 0, a => {[a]}
  | m + 1, a => (nbr a).biUnion fun b => (walks nbr m b).image (a :: ·)

theorem card_walks_le (nbr : J → Finset J) {Δ : ℕ} (h : ∀ a, (nbr a).card ≤ Δ) (m : ℕ)
    (a : J) : (walks nbr m a).card ≤ Δ ^ m := by
  induction m generalizing a with
  | zero => simp [walks]
  | succ m ih =>
    rw [pow_succ']
    refine (Finset.card_biUnion_le_card_mul _ _ (Δ ^ m) fun b _ => ?_).trans
      (Nat.mul_le_mul_right _ (h a))
    exact Finset.card_image_le.trans (ih b)

theorem mem_walks (nbr : J → Finset J) (l : List J) (a : J)
    (h : List.IsChain (fun a b => b ∈ nbr a) (a :: l)) : a :: l ∈ walks nbr l.length a := by
  induction l generalizing a with
  | nil => simp [walks]
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    exact Finset.mem_biUnion.mpr ⟨b, h.1, Finset.mem_image.mpr ⟨b :: l, ih b h.2, rfl⟩⟩

/-- A connected set is the set of vertices of a walk of twice its size. -/
theorem exists_walk (r : J → J → Prop) (hr : ∀ a, r a a) (hs : ∀ a b, r a b → r b a)
    (B : Finset J) (a : J) (ha : a ∈ B)
    (hconn : ∀ b ∈ B, Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ r x y) a b)
    {k : ℕ} (hk : B.card ≤ k) :
    ∃ l : List J, l.length = 2 * k ∧ List.IsChain r (a :: l) ∧ (a :: l).toFinset = B := by
  have pad : ∀ (m : ℕ) (l : List J), List.IsChain r (a :: l) →
      List.IsChain r (a :: (List.replicate m a ++ l)) ∧
        (a :: (List.replicate m a ++ l)).toFinset = (a :: l).toFinset := by
    intro m l hl
    induction m with
    | zero => exact ⟨hl, rfl⟩
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append]
      refine ⟨List.isChain_cons_cons.mpr ⟨hr a, ih.1⟩, ?_⟩
      rw [List.toFinset_cons, ih.2]
      exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr List.mem_cons_self)
  have grow : ∀ m, 1 ≤ m → m ≤ B.card → ∃ l : List J, l.length + 2 = 2 * m ∧
      List.IsChain r (a :: l) ∧ (a :: l).toFinset ⊆ B ∧ m ≤ (a :: l).toFinset.card := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      exact ⟨[], rfl, List.isChain_singleton a, by simpa using ha, by simp⟩
    | succ m hm ih =>
      intro hmB
      obtain ⟨l, hlen, hch, hsub, hcard⟩ := ih (by omega)
      by_cases hbig : m + 1 ≤ (a :: l).toFinset.card
      · have h2 := pad 2 l hch
        refine ⟨List.replicate 2 a ++ l, ?_, h2.1, h2.2 ▸ hsub, h2.2 ▸ hbig⟩
        rw [List.length_append, List.length_replicate]
        omega
      have hne : ∃ v ∈ B, v ∉ (a :: l).toFinset := by
        by_contra! h
        have := Finset.card_le_card (show B ⊆ (a :: l).toFinset from h)
        omega
      obtain ⟨v, hvB, hv⟩ := hne
      have hedge : ∀ w, Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ r x y) a w →
          w ∈ (a :: l).toFinset ∨
            ∃ u ∈ (a :: l).toFinset, ∃ v ∈ B, v ∉ (a :: l).toFinset ∧ r u v := by
        intro w hw
        induction hw with
        | refl => exact Or.inl (List.mem_toFinset.mpr List.mem_cons_self)
        | @tail b c _ hbc ih =>
          rcases ih with hb | h
          · by_cases hc : c ∈ (a :: l).toFinset
            · exact Or.inl hc
            · exact Or.inr ⟨b, hb, c, hbc.2.1, hc, hbc.2.2⟩
          · exact Or.inr h
      obtain ⟨u, hu, w, hwB, hw, huw⟩ := (hedge v (hconn v hvB)).resolve_left hv
      obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem (List.mem_toFinset.mp hu)
      have hch' : List.IsChain r (l1 ++ u :: w :: u :: l2) := by
        rw [hsplit, List.isChain_split] at hch
        rw [List.isChain_split]
        exact ⟨hch.1, List.isChain_cons_cons.mpr
          ⟨huw, List.isChain_cons_cons.mpr ⟨hs _ _ huw, hch.2⟩⟩⟩
      obtain ⟨l', hl'⟩ : ∃ l', l1 ++ u :: w :: u :: l2 = a :: l' := by
        cases l1 with
        | nil =>
          rw [List.nil_append] at hsplit ⊢
          exact ⟨w :: u :: l2, by rw [(List.cons.inj hsplit).1]⟩
        | cons c l1 =>
          rw [List.cons_append] at hsplit ⊢
          exact ⟨_, by rw [(List.cons.inj hsplit).1]⟩
      have hfin : (a :: l').toFinset = insert w (a :: l).toFinset := by
        rw [← hl', hsplit]
        ext z
        simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto
      have hlen' : l'.length = l.length + 2 := by
        have h1 := congrArg List.length hl'
        have h2 := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at h1 h2
        omega
      refine ⟨l', by omega, hl' ▸ hch', ?_, ?_⟩
      · rw [hfin]
        exact Finset.insert_subset hwB hsub
      · rw [hfin, Finset.card_insert_of_notMem hw]
        omega
  have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨a, ha⟩
  obtain ⟨l, hlen, hch, hsub, hcard⟩ := grow B.card hpos le_rfl
  have heq : (a :: l).toFinset = B := Finset.eq_of_subset_of_card_le hsub hcard
  have h2 := pad (2 * k - l.length) l hch
  refine ⟨List.replicate (2 * k - l.length) a ++ l, ?_, h2.1, h2.2.trans heq⟩
  rw [List.length_append, List.length_replicate]
  omega

end Walk

end SigmaModel.HistoryWordCount
