module

public import Phi44.Proofs.Foundations.GPPS.Switch.Reader
public import Phi44.Proofs.Foundations.GPPS.Switch.Marks
public import Phi44.Proofs.Foundations.GPPS.Switch.Padding
import Phi44.Proofs.Foundations.GPPS.Switch.Compression
import all Phi44.Proofs.Foundations.GPPS.Switch.Reader

/-! # The microscopic and tangled pairing events

The added blocks of the padded second current have no exterior bonds in the
switching subgraph. Hence a marked point in the smaller volume can only
reach other points in that volume, and contracting unmarked points gives
the pairing event in GPPS Definition 3.10.
-/

open Filter Relation
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

public abbrev pairingCore {V : Type} (U : Finset V) (ghost : Bool) (x : Option V) : Prop :=
  x.elim (ghost = true) (· ∈ U)

private theorem microVertices_iff_core {V : Type} (U : Finset V) (ghost : Bool) {N : ℕ}
    (u : Option (V × Fin N)) : u ∈ microVertices U N ghost ↔ pairingCore U ghost (blockSite u) := by
  cases u with
  | none => exact mem_microVertices_none U N ghost
  | some z => exact mem_microVertices_some U ghost z.1 z.2

private theorem masked_edge_forward {V : Type} {N : ℕ} (U' : Finset V) (ghost' : Bool)
    (q : Current (Option (V × Fin N))) (u v : Option (V × Fin N))
    (hu : pairingCore U' ghost' (blockSite u))
    (h : u ≠ v ∧ 0 < restrictBonds (paddedBonds U' ghost') q s(u, v)) :
    pairingCore U' ghost' (blockSite v) ∧ (microInterior q u v ∨ microExterior q u v) := by
  classical
  by_cases hp : paddedBonds U' ghost' s(u, v)
  · have hc : 0 < q s(u, v) := by simpa [restrictBonds, hp] using h.2
    by_cases hs : blockSite u = blockSite v
    · exact ⟨hs ▸ hu, Or.inl ⟨hs, h.1, hc⟩⟩
    · have hp' : ∀ z ∈ s(blockSite u, blockSite v), InVolume U' ghost' z :=
        hp.resolve_left (fun h => hs (Sym2.mk_isDiag_iff.mp h))
      exact ⟨hp' _ (Sym2.mem_mk_right _ _), Or.inr ⟨hs, h.1, hc⟩⟩
  · simp [restrictBonds, hp] at h

private theorem masked_edge_backward {V : Type} {N : ℕ} (U' : Finset V) (ghost' : Bool)
    (q : Current (Option (V × Fin N))) (u v : Option (V × Fin N))
    (hu : pairingCore U' ghost' (blockSite u)) (hv : pairingCore U' ghost' (blockSite v))
    (h : microInterior q u v ∨ microExterior q u v) :
    u ≠ v ∧ 0 < restrictBonds (paddedBonds U' ghost') q s(u, v) := by
  classical
  have hp : paddedBonds U' ghost' s(u, v) := by
    refine Or.inr fun z hz => ?_
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hu
    · exact hv
  obtain ⟨hne, hn⟩ := h.elim And.right And.right
  exact ⟨hne, by simpa [restrictBonds, hp] using hn⟩

private theorem masked_connected_core {V : Type} {N : ℕ} (U U' : Finset V) (ghost ghost' : Bool)
    (hU : U' ⊆ U) (hg : ghost' = true → ghost = true) (q : Current (Option (V × Fin N)))
    {u v : Option (V × Fin N)} (hu : pairingCore U' ghost' (blockSite u)) :
    IsingConnected (microVertices U N ghost) (restrictBonds (paddedBonds U' ghost') q) u v ↔
      ReflTransGen (fun a b => pairingCore U' ghost' (blockSite a) ∧ pairingCore U' ghost' (blockSite b) ∧
        (microInterior q a b ∨ microExterior q a b)) u v := by
  constructor
  · intro h
    suffices pairingCore U' ghost' (blockSite v) ∧
        ReflTransGen (fun a b => pairingCore U' ghost' (blockSite a) ∧ pairingCore U' ghost' (blockSite b) ∧
          (microInterior q a b ∨ microExterior q a b)) u v from this.2
    induction h with
    | refl => exact ⟨hu, ReflTransGen.refl⟩
    | @tail a b _ hab ih =>
      have hh := masked_edge_forward U' ghost' q a b ih.1 hab.2.2
      exact ⟨hh.1, ih.2.tail ⟨ih.1, hh.1, hh.2⟩⟩
  · intro h
    have hm (a : Option (V × Fin N)) (ha : pairingCore U' ghost' (blockSite a)) :
        a ∈ microVertices U N ghost :=
      microVertices_mono hU hg ((microVertices_iff_core U' ghost' a).mpr ha)
    apply ReflTransGen.mono _ _ _ h
    intro a b hab
    exact ⟨hm a hab.1, hm b hab.2.1, masked_edge_backward U' ghost' q a b hab.1 hab.2.1 hab.2.2⟩

private theorem kept_exterior {V : Type} {N : ℕ} (U : Finset V) (ghost : Bool) (C : Moment V)
    (q : Current (Option (V × Fin N))) (hq : Supported (microVolume U N) ghost q)
    (a b : Option (V × Fin N)) (hab : microExterior q a b) :
    a ∈ keptPoints U ghost C q ∧ b ∈ keptPoints U ghost C q := by
  have he : s(a, b) ∈ q.support := Finsupp.mem_support_iff.mpr hab.2.2.ne'
  have hu (z : Option (V × Fin N)) (hz : z ∈ s(a, b)) :
      pairingCore U ghost (blockSite z) := by
    have hh := (hq _ he).2 z hz
    cases z with
    | none => exact hh
    | some z => simpa [blockSite, InVolume, microVolume] using hh
  exact ⟨⟨hu a (Sym2.mem_mk_left _ _), Or.inr ⟨b, hab⟩⟩,
    ⟨hu b (Sym2.mem_mk_right _ _), Or.inr ⟨a, exterior_symm hab⟩⟩⟩

private theorem reader_adj_iff {V : Type} {N : ℕ} (U : Finset V) (ghost : Bool) (C : Moment V)
    (q : Current (Option (V × Fin N))) {u v : Option (V × Fin N)}
    (hu : u ∈ keptPoints U ghost C q) (hv : v ∈ keptPoints U ghost C q) :
    (microReader U ghost C q).adj (microLabel C u) (microLabel C v) ↔
      (u ≠ v ∧ ReflTransGen (microInterior q) u v) ∨ microExterior q u v := by
  let e := microReaderEquiv (U : Set V) ghost C q
  exact (show _ ↔ (microReader U ghost C q).graph.Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩) from
    ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(e ⟨u, hu⟩).property, (e ⟨v, hv⟩).property, h⟩⟩).trans
      (microReader_adj U ghost C q ⟨u, hu⟩ ⟨v, hv⟩)

private theorem reader_connected_iff {V : Type} {N : ℕ} (U U' : Finset V) (ghost ghost' : Bool)
    (C : Moment V) (q : Current (Option (V × Fin N))) {u v : Option (V × Fin N)}
    (hu : u ∈ keptPoints U ghost C q) :
    ReflTransGen (fun a b => a ∈ keptPoints U ghost C q ∧ b ∈ keptPoints U ghost C q ∧
      pairingCore U' ghost' (blockSite a) ∧ pairingCore U' ghost' (blockSite b) ∧
      ((a ≠ b ∧ ReflTransGen (microInterior q) a b) ∨ microExterior q a b)) u v ↔
      ReflTransGen (fun a b => pairingCore U' ghost' (a.map Prod.fst) ∧ pairingCore U' ghost' (b.map Prod.fst) ∧
        (microReader U ghost C q).adj a b) (microLabel C u) (microLabel C v) := by
  let edge a b := a ∈ keptPoints U ghost C q ∧ b ∈ keptPoints U ghost C q ∧
    pairingCore U' ghost' (blockSite a) ∧ pairingCore U' ghost' (blockSite b) ∧
    ((a ≠ b ∧ ReflTransGen (microInterior q) a b) ∨ microExterior q a b)
  let rel (a b : TangledVertex V (Port V)) :=
    pairingCore U' ghost' (a.map Prod.fst) ∧ pairingCore U' ghost' (b.map Prod.fst) ∧
      (microReader U ghost C q).adj a b
  change ReflTransGen edge u v ↔ ReflTransGen rel (microLabel C u) (microLabel C v)
  constructor
  · apply ReflTransGen.lift (microLabel C)
    rintro a b ⟨ha, hb, ha', hb', hab⟩
    exact ⟨microLabel_site C a ▸ ha', microLabel_site C b ▸ hb', (reader_adj_iff U ghost C q ha hb).mpr hab⟩
  · intro h
    have step {w} (h : ReflTransGen rel (microLabel C u) w) :
        ∃ a ∈ keptPoints U ghost C q, microLabel C a = w ∧ ReflTransGen edge u a := by
      induction h with
      | refl => exact ⟨u, hu, rfl, ReflTransGen.refl⟩
      | @tail a b _ hab ih =>
        obtain ⟨x, hx, rfl, hux⟩ := ih
        have hadj := hab.2.2
        obtain ⟨ha, hb, _, ⟨y, hy, rfl⟩, _⟩ := hab
        simp only [microLabel_site] at ha hb
        exact ⟨y, hy, rfl, hux.tail ⟨hx, hy, ha, hb,
          (reader_adj_iff U ghost C q hx hy).mp hadj⟩⟩
    obtain ⟨w, _, he, hw⟩ := step h
    rwa [microLabel_injective C he] at hw

/-- Connectivity in the padded switching subgraph is the connectivity of
numbered kept points in the smaller induced reader. -/
public theorem masked_connected_reader {V : Type} {N : ℕ} (U U' : Finset V) (ghost ghost' : Bool)
    (hU : U' ⊆ U) (hg : ghost' = true → ghost = true) (C : Moment V)
    (q : Current (Option (V × Fin N))) (hq : Supported (microVolume U N) ghost q)
    {u v : Option (V × Fin N)} (hu : u ∈ keptPoints U ghost C q) (hv : v ∈ keptPoints U ghost C q)
    (hcore : pairingCore U' ghost' (blockSite u)) :
    IsingConnected (microVertices U N ghost) (restrictBonds (paddedBonds U' ghost') q) u v ↔
      ReflTransGen (fun a b => pairingCore U' ghost' (a.map Prod.fst) ∧ pairingCore U' ghost' (b.map Prod.fst) ∧
        (microReader U ghost C q).adj a b) (microLabel C u) (microLabel C v) := by
  exact (masked_connected_core U U' ghost ghost' hU hg q hcore).trans
    ((compressed_connected_iff blockSite (microInterior q) (microExterior q)
      (fun a b h => h.1) (keptPoints U ghost C q) (kept_exterior U ghost C q hq)
      {z | pairingCore U' ghost' z} hu hv).trans (reader_connected_iff U U' ghost ghost' C q hu))

private theorem second_mark_kept {V : Type} {N : ℕ} (U U' : Finset V) (ghost ghost' : Bool)
    (hU : U' ⊆ U) (hg : ghost' = true → ghost = true) (A B : Moment V)
    (q : Current (Option (V × Fin N))) (u : Option (V × Fin N))
    (hu : u ∈ microMarks U' N ghost' A B) :
    u ∈ keptPoints U ghost (A + B) q ∧ pairingCore U' ghost' (blockSite u) := by
  have hc := (microVertices_iff_core U' ghost' u).mp
    (microMarks_subset U' N ghost' A B hu)
  refine ⟨⟨(microVertices_iff_core U ghost u).mp
      (microVertices_mono hU hg ((microVertices_iff_core U' ghost' u).mpr hc)), Or.inl ?_⟩, hc⟩
  cases u with
  | none => exact True.intro
  | some z => exact ((mem_microMarks_some U' ghost' A B z.1 z.2).mp hu).2.2

private theorem map_second_marks {V : Type} {N : ℕ} (U' : Finset V) (ghost' : Bool)
    (A B : Moment V) (hN : ∀ x ∈ U', A x + B x ≤ N) :
    by
      classical
      exact (microMarks U' N ghost' A B).map ⟨microLabel (A + B), microLabel_injective _⟩ =
        (U'.biUnion fun x => (Finset.range (B x)).image (fun i => some (x, Sum.inr (A x + i)))) ∪
          (if ghost' = true ∧ Odd (∑ x ∈ U', B x) then {none} else ∅) := by
  classical
  ext p
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    cases u with
    | none =>
      exact Or.inr (by simp [microLabel, (mem_microMarks_none U' N ghost' A B).mp hu])
    | some z =>
      obtain ⟨x, i⟩ := z
      obtain ⟨hx, hA, hi⟩ := (mem_microMarks_some U' ghost' A B x i).mp hu
      refine Or.inl ⟨x, hx, i.val - A x, by omega, ?_⟩
      simp only [microLabel, Pi.add_apply, hi, ite_true, Nat.add_sub_of_le hA]
  · rintro (⟨x, hx, i, hi, rfl⟩ | hp)
    · let j : Fin N := ⟨A x + i, by have := hN x hx; omega⟩
      refine ⟨some (x, j), (mem_microMarks_some U' ghost' A B x j).mpr
        ⟨hx, Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩, ?_⟩
      have hj : j.val < A x + B x := Nat.add_lt_add_left hi _
      simp [microLabel, hj, j]
    · split at hp
      next h =>
        obtain rfl := Finset.mem_singleton.mp hp
        exact ⟨none, (mem_microMarks_none U' N ghost' A B).mpr h, rfl⟩
      next => exact (Finset.notMem_empty _ hp).elim

/-- In the switched microscopic term, the second marks are exactly the last
ordinary labels and the ghost mark specified in `TangledPairing`. -/
public theorem ising_pairing_reader {V : Type} {N : ℕ} (U U' : Finset V) (ghost ghost' : Bool)
    (hU : U' ⊆ U) (hg : ghost' = true → ghost = true) (A B : Moment V)
    (hN : ∀ x ∈ U', A x + B x ≤ N) (q : Current (Option (V × Fin N)))
    (hq : Supported (microVolume U N) ghost q) :
    IsingPairing (microVertices U N ghost) (microMarks U' N ghost' A B)
      (restrictBonds (paddedBonds U' ghost') q) ↔
      TangledPairing U' ghost' A B (microReader U ghost (A + B) q).adj := by
  classical
  let M := microMarks U' N ghost' A B
  let e : Option (V × Fin N) ↪ TangledVertex V (Port V) :=
    ⟨microLabel (A + B), microLabel_injective _⟩
  let I := IsingConnected (microVertices U N ghost) (restrictBonds (paddedBonds U' ghost') q)
  let siteCore (v : TangledVertex V (Port V)) := v.elim (ghost' = true) (fun u => u.1 ∈ U')
  let R (a b : TangledVertex V (Port V)) := siteCore a ∧ siteCore b ∧
    (microReader U ghost (A + B) q).adj a b
  have hc : siteCore = fun v => pairingCore U' ghost' (v.map Prod.fst) := by
    funext v
    cases v <;> rfl
  have hconn (u v : Option (V × Fin N)) (hu : u ∈ M) (hv : v ∈ M) :
      I u v ↔ ReflTransGen R (e u) (e v) := by
    have hu' := second_mark_kept U U' ghost ghost' hU hg A B q u hu
    have hv' := second_mark_kept U U' ghost ghost' hU hg A B q v hv
    unfold R
    rw [hc]
    exact masked_connected_reader U U' ghost ghost' hU hg (A + B) q hq hu'.1 hv'.1 hu'.2
  have he (u : Option (V × Fin N)) (hu : u ∈ M) :
      (M.filter (I u)).map e = (M.map e).filter (ReflTransGen R (e u)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hv, h⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v, hv, rfl⟩, (hconn u v hu hv).mp h⟩
    · intro hz
      obtain ⟨hz, h⟩ := Finset.mem_filter.mp hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, (hconn u v hu hv).mpr h⟩, rfl⟩
  unfold TangledPairing IsingPairing
  dsimp only
  rw [← map_second_marks U' ghost' A B hN]
  change (∀ u ∈ M, Even (M.filter (I u)).card) ↔
    ∀ z ∈ M.map e, Even ((M.map e).filter (ReflTransGen R z)).card
  constructor
  · intro h z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    rw [← he u hu, Finset.card_map]
    exact h u hu
  · intro h u hu
    have hh := h (e u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    rwa [← he u hu, Finset.card_map] at hh

end Phi44.Proofs.GPPS.Switch
