module

public import SigmaModel.Proofs.Bg.Polymer.Tree.Edges
public import Mathlib.Data.Finset.Max

/-!
Greedy cancellation for `LocCoverPartition` with compulsory edges (L2910–L2912).
The cancellation follows `SigmaModel/Proofs/Bg/Polymer/Tree/GreedyTree.lean`.
-/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.LocPartitionProof

open Bg.Polymer Bg.Polymer.TreeEdges Finset SimpleGraph

variable {V : Type*}

private def earlier (rank : Sym2 V → ℕ) (E : Finset (Sym2 V)) (e : Sym2 V) :
    Finset (Sym2 V) := E.filter (fun d => rank d < rank e)

private def active (rank : Sym2 V → ℕ) (E : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x, y) ∧ (graph (earlier rank E e)).Reachable x y

private def toggle (E : Finset (Sym2 V)) (e : Sym2 V) : Finset (Sym2 V) :=
  if e ∈ E then E.erase e else insert e E

private theorem toggle_mem_of_ne (E : Finset (Sym2 V)) {e d : Sym2 V} (h : d ≠ e) :
    d ∈ toggle E e ↔ d ∈ E := by
  by_cases he : e ∈ E <;> simp [toggle, he, h]

private theorem toggle_involutive (E : Finset (Sym2 V)) (e : Sym2 V) :
    toggle (toggle E e) e = E := by
  by_cases he : e ∈ E <;> simp [toggle, he]

private theorem toggle_ne (E : Finset (Sym2 V)) (e : Sym2 V) : toggle E e ≠ E := by
  intro h
  by_cases he : e ∈ E
  · have := congrArg (fun S : Finset (Sym2 V) => e ∈ S) h
    simp [toggle, he] at this
  · have := congrArg (fun S : Finset (Sym2 V) => e ∈ S) h
    simp [toggle, he] at this

private theorem earlier_toggle (rank : Sym2 V → ℕ) (E : Finset (Sym2 V))
    {e d : Sym2 V} (h : rank d ≤ rank e) :
    earlier rank (toggle E e) d = earlier rank E d := by
  ext a
  simp only [earlier, mem_filter]
  by_cases ha : rank a < rank d
  · have hne : a ≠ e := fun hEq => (not_lt_of_ge h) (hEq ▸ ha)
    rw [toggle_mem_of_ne E hne]
  · simp [ha]

private theorem active_toggle (rank : Sym2 V → ℕ) (E : Finset (Sym2 V))
    {e d : Sym2 V} (h : rank d ≤ rank e) :
    active rank (toggle E e) d ↔ active rank E d := by
  unfold active
  rw [earlier_toggle rank E h]

variable [Fintype V]

private theorem reachable_toggle {G : SimpleGraph V} (rank : Sym2 V → ℕ)
    {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset) {e : Sym2 V} (heG : e ∈ G.edgeFinset)
    (he : active rank E e) (x y : V) :
    (graph (toggle E e)).Reachable x y ↔ (graph E).Reachable x y := by
  have aux : ∀ {S : Finset (Sym2 V)}, S ⊆ G.edgeFinset → e ∉ S →
      active rank S e → ∀ u v,
      (graph (insert e S)).Reachable u v ↔ (graph S).Reachable u v := by
    intro S hS _ ha u v
    have hIns : insert e S ⊆ G.edgeFinset := insert_subset heG hS
    rcases ha with ⟨a, b, hab, hp⟩
    have hp' := hp.mono (graph_mono (filter_subset _ _))
    refine ⟨fun h => ?_, Reachable.mono (graph_mono (subset_insert _ _))⟩
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Reachable.refl _
    | @tail w z _ hwz ih =>
      rcases mem_insert.mp ((graph_adj hIns).mp hwz) with hew | hs
      · rcases Sym2.eq_iff.mp (hew.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih.trans hp'
        · exact ih.trans hp'.symm
      · exact ih.trans ((graph_adj hS).mpr hs).reachable
  by_cases hm : e ∈ E
  · have ha := (active_toggle rank E (e := e) (d := e) le_rfl).mpr he
    rw [toggle, ite_eq_left hm] at ha ⊢
    have h := aux ((erase_subset e E).trans hE) (notMem_erase e E) ha x y
    rwa [insert_erase hm, iff_comm] at h
  · simpa only [toggle, ite_eq_right hm] using aux hE hm he x y

private theorem acyclic_of_no_active {G : SimpleGraph V} (rank : Sym2 V → ℕ)
    (hrank : Function.Injective rank) (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset)
    (h : ∀ e ∈ E, ¬ active rank E e) : (graph E).IsAcyclic := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · rw [graph_empty]
      exact isAcyclic_bot
    obtain ⟨e, he, hmax⟩ := exists_max_image E rank hne
    have hless : earlier rank E e = E.erase e := by
      ext d
      simp only [earlier, mem_filter, mem_erase]
      exact ⟨fun ⟨hd, hlt⟩ => ⟨fun hd' => (ne_of_lt hlt) (congrArg rank hd'), hd⟩,
        fun ⟨hde, hd⟩ => ⟨hd, lt_of_le_of_ne (hmax d hd) (hrank.ne hde)⟩⟩
    have ha : (graph (E.erase e)).IsAcyclic := by
      refine ih _ (erase_ssubset he) ((erase_subset _ _).trans hE) (fun d hd hd' => ?_)
      obtain ⟨x, y, hxy, hp⟩ := hd'
      exact h d (mem_of_mem_erase hd) ⟨x, y, hxy,
        hp.mono (graph_mono (filter_subset_filter _ (erase_subset _ _)))⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hn : ¬ (graph (E.erase s(x, y))).Reachable x y := by
        intro hp
        exact h _ he ⟨x, y, rfl, hless.symm ▸ hp⟩
      have hh := ha.sup_edge_of_not_reachable hn
      rw [sup_comm] at hh
      change (fromEdgeSet {s(x, y)} ⊔ graph (E.erase s(x, y))).IsAcyclic at hh
      rwa [← graph_insert, insert_erase he] at hh

omit [Fintype V] in
private theorem sign_toggle (E : Finset (Sym2 V)) (e : Sym2 V) :
    (-1 : ℤ) ^ E.card + (-1) ^ (toggle E e).card = 0 := by
  by_cases he : e ∈ E
  · have hc := card_insert_of_notMem (notMem_erase e E)
    rw [insert_erase he] at hc
    rw [toggle, ite_eq_left he, hc, pow_succ, mul_neg_one, neg_add_cancel]
  · simp [toggle, he, card_insert_of_notMem, pow_succ]

omit [Fintype V] in
private theorem least_active (O : Finset (Sym2 V)) (rank : Sym2 V → ℕ)
    (E : Finset (Sym2 V)) (h : ∃ e ∈ O, active rank E e) :
    ∃ e ∈ O, active rank E e ∧ ∀ d ∈ O, active rank E d → rank e ≤ rank d := by
  obtain ⟨e, he, hm⟩ := exists_min_image (O.filter (active rank E)) rank
    (by obtain ⟨e, he, ha⟩ := h; exact ⟨e, mem_filter.mpr ⟨he, ha⟩⟩)
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2,
    fun d hd ha => hm d (mem_filter.mpr ⟨hd, ha⟩)⟩

private theorem active_sum_zero [Nonempty V] (G : SimpleGraph V) (rank : Sym2 V → ℕ)
    (hrank : Function.Injective rank) (B : Finset (Sym2 V))
    (S : Finset (Finset (Sym2 V)))
    (hS : ∀ E, E ∈ S ↔ E ⊆ G.edgeFinset ∧ B ⊆ E ∧ (graph E).Connected) :
    (∑ E ∈ S.filter (fun E => ∃ e ∈ G.edgeFinset \ B, active rank E e),
      (-1 : ℤ) ^ E.card) = 0 := by
  let O := G.edgeFinset \ B
  let A := S.filter (fun E => ∃ e ∈ O, active rank E e)
  let pick (E : Finset (Sym2 V)) (hE : E ∈ A) :=
    (least_active O rank E (mem_filter.mp hE).2).choose
  have pick_spec (E : Finset (Sym2 V)) (hE : E ∈ A) :=
    (least_active O rank E (mem_filter.mp hE).2).choose_spec
  have closed (E : Finset (Sym2 V)) (hE : E ∈ A) : toggle E (pick E hE) ∈ A := by
    have ⟨he, ha, _⟩ := pick_spec E hE
    obtain ⟨hs, hb, hc⟩ := (hS E).mp (mem_filter.mp hE).1
    have ⟨heG, heB⟩ := mem_sdiff.mp he
    refine mem_filter.mpr ⟨(hS _).mpr ⟨?_, ?_, ?_⟩, pick E hE, he, ?_⟩
    · unfold toggle
      split
      · exact (erase_subset _ _).trans hs
      · exact insert_subset heG hs
    · intro d hd
      have hn : d ≠ pick E hE := by
        intro heq
        change pick E hE ∉ B at heB
        exact heB (heq ▸ hd)
      exact (toggle_mem_of_ne E hn).mpr (hb hd)
    · exact ⟨fun x y => (reachable_toggle rank hs heG ha x y).mpr (hc x y)⟩
    · exact (active_toggle rank E le_rfl).mpr ha
  refine sum_involution (fun E hE => toggle E (pick E hE)) ?_ ?_ closed ?_
  · exact fun E hE => sign_toggle E (pick E hE)
  · exact fun E hE _ => toggle_ne E (pick E hE)
  · intro E hE
    let e := pick E hE
    let d := pick (toggle E e) (closed E hE)
    have ⟨he, ha, hm⟩ := pick_spec E hE
    have ⟨hd, hd', hdm⟩ := pick_spec (toggle E e) (closed E hE)
    have hde : rank d ≤ rank e := hdm e he ((active_toggle rank E le_rfl).mpr ha)
    have hed : rank e ≤ rank d := hm d hd ((active_toggle rank E hde).mp hd')
    change toggle (toggle E e) d = E
    rw [hrank (le_antisymm hde hed), toggle_involutive]

private theorem no_active_in_forest {G : SimpleGraph V} {B : Finset (Sym2 V)}
    (hB : B ⊆ G.edgeFinset) (hforest : (graph B).IsAcyclic)
    (rank : Sym2 V → ℕ) {E : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ B) (hprev : earlier rank E e ⊆ B) : ¬ active rank E e := by
  rintro ⟨x, y, rfl, hr⟩
  have hxy := (graph_adj hB).mpr he
  have he' : s(x, y) ∈ (graph B).edgeSet := hxy
  have hbridge := isAcyclic_iff_forall_isBridge.mp hforest he'
  rw [isBridge_iff] at hbridge
  apply hbridge
  apply hr.mono
  intro u v huv
  have hh := (graph_adj (hprev.trans hB)).mp huv
  have hne : s(u, v) ≠ s(x, y) := by
    intro heq
    have hlt := (mem_filter.mp hh).2
    rw [heq] at hlt
    exact (lt_irrefl _) hlt
  simpa [deleteEdges_adj, Set.mem_singleton_iff] using
    And.intro ((graph_adj hB).mpr (hprev hh)) hne

private theorem forest_signed_bound [Nonempty V] (G : SimpleGraph V)
    (B : Finset (Sym2 V)) (hB : B ⊆ G.edgeFinset) (hforest : (graph B).IsAcyclic) :
    (∑ E ∈ G.edgeFinset.powerset.filter (fun E => B ⊆ E ∧ (graph E).Connected),
      (-1 : ℤ) ^ E.card).natAbs ≤ spanningTreeCount G := by
  let f := Fintype.equivFin (Sym2 V)
  let r : Sym2 V → ℕ := fun e => (f e).val
  let N := Fintype.card (Sym2 V)
  let rank (e : Sym2 V) := if e ∈ B then r e else N + r e
  have hlt (e : Sym2 V) : r e < N := (f e).isLt
  have hrank : Function.Injective rank := by
    intro e d h
    apply f.injective
    apply Fin.ext
    change r e = r d
    unfold rank at h
    split at h <;> split at h <;> have := hlt e <;> have := hlt d <;> omega
  let S := G.edgeFinset.powerset.filter (fun E => B ⊆ E ∧ (graph E).Connected)
  have hS (E : Finset (Sym2 V)) : E ∈ S ↔
      E ⊆ G.edgeFinset ∧ B ⊆ E ∧ (graph E).Connected := by simp [S]
  let p := fun E => ∃ e ∈ G.edgeFinset \ B, active rank E e
  have hz : (∑ E ∈ S.filter p, (-1 : ℤ) ^ E.card) = 0 :=
    active_sum_zero G rank hrank B S hS
  change (∑ E ∈ S, (-1 : ℤ) ^ E.card).natAbs ≤ _
  rw [← sum_filter_add_sum_filter_not S p, hz, zero_add]
  refine (Int.natAbs_sum_le _ _).trans ?_
  simp only [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, sum_const, smul_eq_mul,
    mul_one]
  apply card_le_card
  intro E hE
  obtain ⟨hs, hn⟩ := mem_filter.mp hE
  obtain ⟨hsub, _, hc⟩ := (hS E).mp hs
  have ha := acyclic_of_no_active rank hrank E hsub (fun e he hact => ?_)
  · exact mem_filter.mpr ⟨mem_powerset.mpr hsub, show (graph E).IsTree from ⟨hc, ha⟩⟩
  · by_cases hem : e ∈ B
    · refine no_active_in_forest hB hforest rank hem (fun d hd => ?_) hact
      have hlt' := (mem_filter.mp hd).2
      by_contra hdB
      simp only [rank, ite_eq_left hem, ite_eq_right hdB] at hlt'
      have he' := hlt e
      omega
    · exact hn ⟨e, mem_sdiff.mpr ⟨hsub he, hem⟩, hact⟩

private theorem graph_edgeFinset (G : SimpleGraph V) : graph G.edgeFinset = G := by
  ext x y
  exact (graph_adj (G := G) (Subset.refl _)).trans mem_edgeFinset

omit [Fintype V] in
private theorem graph_union (B E : Finset (Sym2 V)) : graph (B ∪ E) = graph B ⊔ graph E := by
  ext x y
  simp only [graph, fromEdgeSet_adj, sup_adj, coe_union, Set.mem_union, or_and_right]

omit [Fintype V] in
private theorem union_reachable {B F : Finset (Sym2 V)}
    (hle : B ⊆ F) (hr : (graph B).Reachable = (graph F).Reachable)
    (E : Finset (Sym2 V)) (x y : V) :
    (graph (B ∪ E)).Reachable x y ↔ (graph (F ∪ E)).Reachable x y := by
  refine ⟨Reachable.mono (graph_mono (union_subset_union hle Subset.rfl)), ?_⟩
  intro h
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Reachable.refl _
  | @tail a b _ hab ih =>
    rw [graph_union, sup_adj] at hab
    have hrab : (graph (B ∪ E)).Reachable a b := by
      rw [graph_union]
      rcases hab with hab | hab
      · exact (show (graph B).Reachable a b from hr.symm ▸ hab.reachable).mono le_sup_left
      · exact hab.reachable.mono le_sup_right
    exact ih.trans hrab

/-- The signed connected sum with specified compulsory edges obeys the same tree bound. -/
theorem compulsory_signed_bound [Nonempty V] (G : SimpleGraph V) (F : Finset (Sym2 V))
    (hF : F ⊆ G.edgeFinset) :
    (∑ E ∈ G.edgeFinset.powerset.filter (fun E => F ⊆ E ∧ (graph E).Connected),
      (-1 : ℤ) ^ (E \ F).card).natAbs ≤ spanningTreeCount G := by
  obtain ⟨Bgraph, hBF, hBacyc, hreach⟩ := (graph F).exists_isAcyclic_reachable_eq_le
  let B := Bgraph.edgeFinset
  have hBgraph : graph B = Bgraph := graph_edgeFinset _
  have hB : B ⊆ F := (edgeFinset_graph hF) ▸ edgeFinset_mono hBF
  let H := graph (B ∪ (G.edgeFinset \ F))
  have hHG : H ≤ G := by
    intro x y hxy
    have hsub : B ∪ (G.edgeFinset \ F) ⊆ G.edgeFinset :=
      union_subset (hB.trans hF) sdiff_subset
    exact mem_edgeFinset.mp (hsub ((graph_adj hsub).mp hxy))
  have hH : H.edgeFinset = B ∪ (G.edgeFinset \ F) :=
    edgeFinset_graph (union_subset (hB.trans hF) sdiff_subset)
  have hbH : B ⊆ H.edgeFinset := hH.symm ▸ subset_union_left
  have hcB : (graph B).IsAcyclic := hBgraph ▸ hBacyc
  have hconn (E : Finset (Sym2 V)) :
      (graph (B ∪ E)).Connected ↔ (graph (F ∪ E)).Connected := by
    rw [connected_iff, connected_iff]
    exact and_congr_left (fun _ => forall_congr' (fun x => forall_congr'
      (fun y => union_reachable hB (hBgraph ▸ hreach) E x y)))
  let sets (K : SimpleGraph V) (B : Finset (Sym2 V)) :=
    K.edgeFinset.powerset.filter (fun E => B ⊆ E ∧ (graph E).Connected)
  have hsets (K : SimpleGraph V) (B E : Finset (Sym2 V)) :
      E ∈ sets K B ↔ E ⊆ K.edgeFinset ∧ B ⊆ E ∧ (graph E).Connected := by simp [sets]
  have hsign (E : Finset (Sym2 V)) (hE : E ∈ sets H B) :
      (-1 : ℤ) ^ E.card = (-1 : ℤ) ^ B.card * (-1 : ℤ) ^ (E \ B).card := by
    have hb := (hsets H B E).mp hE |>.2.1
    rw [← pow_add, card_sdiff_of_subset hb, Nat.add_sub_of_le (card_le_card hb)]
  have hshift :
      (∑ E ∈ sets G F, (-1 : ℤ) ^ (E \ F).card) =
        ∑ E ∈ sets H B, (-1 : ℤ) ^ (E \ B).card := by
    refine sum_nbij' (fun E => B ∪ (E \ F)) (fun E => F ∪ (E \ B)) ?_ ?_ ?_ ?_ ?_
    · intro E hE
      obtain ⟨hs, hf, hc⟩ := (hsets G F E).mp hE
      have heq : F ∪ (E \ F) = E := by rw [union_comm, sdiff_union_of_subset hf]
      exact (hsets H B _).mpr
        ⟨hH.symm ▸ union_subset_union Subset.rfl (sdiff_subset_sdiff hs le_rfl),
        subset_union_left, (hconn _).mpr (by rwa [heq])⟩
    · intro E hE
      obtain ⟨hs, hb, hc⟩ := (hsets H B E).mp hE
      have ho : E \ B ⊆ G.edgeFinset \ F := by
        intro e he
        exact (mem_union.mp ((hH ▸ hs) (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
      have heq : B ∪ (E \ B) = E := by rw [union_comm, sdiff_union_of_subset hb]
      exact (hsets G F _).mpr ⟨union_subset hF (ho.trans sdiff_subset), subset_union_left,
        (hconn _).mp (by rwa [heq])⟩
    · intro E hE
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint
        (disjoint_of_subset_left (sdiff_subset_sdiff (Subset.refl _) hB) sdiff_disjoint),
        union_comm,
        sdiff_union_of_subset ((hsets G F E).mp hE).2.1]
    · intro E hE
      have ho : Disjoint (E \ B) F := by
        refine Finset.disjoint_left.mpr (fun e he heF => ?_)
        have heH := (hsets H B E).mp hE |>.1 (mem_sdiff.mp he).1
        rcases mem_union.mp (hH ▸ heH) with heB | heO
        · exact (mem_sdiff.mp he).2 heB
        · exact (mem_sdiff.mp heO).2 heF
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint ho, union_comm,
        sdiff_union_of_subset ((hsets H B E).mp hE).2.1]
    · intro E _
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint
        (disjoint_of_subset_left (sdiff_subset_sdiff (Subset.refl _) hB) sdiff_disjoint)]
  change (∑ E ∈ sets G F, (-1 : ℤ) ^ (E \ F).card).natAbs ≤ _
  rw [hshift]
  have hf := forest_signed_bound H B hbH hcB
  change (∑ E ∈ sets H B, (-1 : ℤ) ^ E.card).natAbs ≤ _ at hf
  rw [sum_congr rfl hsign, ← mul_sum, Int.natAbs_mul] at hf
  simp only [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul] at hf
  refine hf.trans ?_
  apply card_le_card
  intro E hE
  obtain ⟨hs, ht⟩ := mem_filter.mp hE
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hs).trans
    (edgeFinset_mono hHG)), ht⟩

end SigmaModel.LocPartitionProof

