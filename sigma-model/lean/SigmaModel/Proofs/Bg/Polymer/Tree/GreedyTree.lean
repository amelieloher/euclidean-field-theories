module

public import SigmaModel.Proofs.Bg.Polymer.Tree.Edges
public import Mathlib.Data.Finset.Max

/-! The greedy edge-order bound `UrsellTree` (L1712, L2910–2912). -/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.Bg

open Polymer Polymer.TreeEdges Finset SimpleGraph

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

private theorem least_active (G : SimpleGraph V) (rank : Sym2 V → ℕ)
    (E : Finset (Sym2 V)) (h : ∃ e ∈ G.edgeFinset, active rank E e) :
    ∃ e ∈ G.edgeFinset, active rank E e ∧
      ∀ d ∈ G.edgeFinset, active rank E d → rank e ≤ rank d := by
  obtain ⟨e, he, hm⟩ := exists_min_image (G.edgeFinset.filter (active rank E)) rank
    (by obtain ⟨e, he, ha⟩ := h; exact ⟨e, mem_filter.mpr ⟨he, ha⟩⟩)
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2,
    fun d hd ha => hm d (mem_filter.mpr ⟨hd, ha⟩)⟩

private theorem active_sum_zero [Nonempty V] (G : SimpleGraph V) (rank : Sym2 V → ℕ)
    (hrank : Function.Injective rank) (S : Finset (Finset (Sym2 V)))
    (hS : ∀ E ∈ S, E ⊆ G.edgeFinset ∧ (graph E).Connected)
    (hmem : ∀ E, E ⊆ G.edgeFinset → (graph E).Connected → E ∈ S) :
    (∑ E ∈ S.filter (fun E => ∃ e ∈ G.edgeFinset, active rank E e), (-1 : ℤ) ^ E.card)
      = 0 := by
  let A := S.filter (fun E => ∃ e ∈ G.edgeFinset, active rank E e)
  let pick (E : Finset (Sym2 V)) (hE : E ∈ A) :=
    (least_active G rank E (mem_filter.mp hE).2).choose
  have pick_spec (E : Finset (Sym2 V)) (hE : E ∈ A) :=
    (least_active G rank E (mem_filter.mp hE).2).choose_spec
  have closed (E : Finset (Sym2 V)) (hE : E ∈ A) : toggle E (pick E hE) ∈ A := by
    have ⟨he, ha, _⟩ := pick_spec E hE
    have ⟨hs, hc⟩ := hS E (mem_filter.mp hE).1
    refine mem_filter.mpr ⟨hmem _ ?_ ?_, pick E hE, he, ?_⟩
    · unfold toggle
      split
      · exact (erase_subset _ _).trans hs
      · exact insert_subset he hs
    · exact ⟨fun x y => (reachable_toggle rank hs he ha x y).mpr (hc x y)⟩
    · exact (active_toggle rank E le_rfl).mpr ha
  refine sum_involution (fun E hE => toggle E (pick E hE)) ?_ ?_ closed ?_
  · intro E hE
    exact sign_toggle E (pick E hE)
  · intro E hE _
    exact toggle_ne E (pick E hE)
  · intro E hE
    let e := pick E hE
    let d := pick (toggle E e) (closed E hE)
    have ⟨he, ha, hm⟩ := pick_spec E hE
    have ⟨hd, hd', hdm⟩ := pick_spec (toggle E e) (closed E hE)
    have hde : rank d ≤ rank e := hdm e he ((active_toggle rank E le_rfl).mpr ha)
    have hed : rank e ≤ rank d := hm d hd ((active_toggle rank E hde).mp hd')
    have : d = e := hrank (le_antisymm hde hed)
    change toggle (toggle E e) d = E
    rw [this, toggle_involutive]

theorem UrsellTree.proof : UrsellTree.Stmt := by
  intro V _ _ G
  let rank : Sym2 V → ℕ := fun e => (Fintype.equivFin (Sym2 V) e).val
  have hrank : Function.Injective rank :=
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)
  let S := G.edgeFinset.powerset.filter (fun E => (graph E).Connected)
  have hS (E : Finset (Sym2 V)) : E ∈ S ↔ E ⊆ G.edgeFinset ∧ (graph E).Connected := by
    simp [S]
  have hU : ursell G = ∑ E ∈ S, (-1 : ℤ) ^ E.card := by
    unfold ursell
    congr 1
    ext E
    simp only [hS, mem_filter, mem_powerset]
    refine and_congr_right (fun hE => ⟨fun h => ⟨fun x y => ?_⟩, fun h x y => ?_⟩)
    · exact (reachable_iff hE x y).mpr (h x y)
    · exact (reachable_iff hE x y).mp (h x y)
  let p := fun E => ∃ e ∈ G.edgeFinset, active rank E e
  have hz : (∑ E ∈ S.filter p, (-1 : ℤ) ^ E.card) = 0 :=
    active_sum_zero G rank hrank S (fun E => (hS E).mp) (fun E hs hc => (hS E).mpr ⟨hs, hc⟩)
  rw [hU, ← sum_filter_add_sum_filter_not S p, hz, zero_add]
  refine (Int.natAbs_sum_le _ _).trans ?_
  simp only [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, sum_const, smul_eq_mul,
    mul_one]
  apply card_le_card
  intro E hE
  obtain ⟨hs, hn⟩ := mem_filter.mp hE
  obtain ⟨hsub, hc⟩ := (hS E).mp hs
  have ha := acyclic_of_no_active rank hrank E hsub
    (fun e he hact => hn ⟨e, hsub he, hact⟩)
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr hsub, ?_⟩
  exact (show (graph E).IsTree from ⟨hc, ha⟩)

end SigmaModel.Bg
