module

public import Phi44Eps.Statements.S5.Currents
public import Phi44Eps.Defs.S6.Colourings
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Boundaries of edge sets over `ZMod 2` (paper, lines 778 and 1500–1502)

The edges of a current `m` are labelled: the pair `e` carries the edges `0, …, m_e - 1`. A set `T` of edges is the colouring with the colour `1` on `T` and `0` off `T`,
and the symmetric difference of two sets is the sum of the colourings in `Fin 2`. The boundary of `T` is the set of the sources of the colour `1`.

* `sources_current_add`: if the edges of `T` change their colour, the sources of both colours change by the boundary of `T`.
* `exists_boundary_of_reachable`: two sites of one cluster are the boundary of a set of edges, a path.
* `exists_boundary_of_evenOnClusters`: a set of sites that meets every cluster in an even number of sites is the boundary of a set of edges.
-/

public section

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs

variable {V : Type*} [Fintype V] [DecidableEq V] {m : Current V}

private theorem mem_sources_iff (k : Current V) (x : V) : x ∈ k.sources ↔ (k.degree x : ZMod 2) = 1 := by
  rw [Current.sources, mem_filter, ZMod.natCast_eq_one_iff_odd]
  simp only [mem_univ, true_and]

private theorem card_add_colour {N : ℕ} (a b : Fin N → Fin 2) (r : Fin 2) :
    ((#{i | (a + b) i = r} : ℕ) : ZMod 2) = (#{i | a i = r} : ℕ) + (#{i | b i = 1} : ℕ) := by
  simp only [card_filter, Nat.cast_sum, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun i _ => ?_
  generalize a i = p
  generalize b i = q
  revert p q r
  decide

/-- **Exchange of the two colours along a set of edges.** If the edges in the set `T` (the edges with `T = 1`) change their colour, the sources of each of the two colours
change by the boundary of `T`. -/
theorem sources_current_add (c T : Colouring m (Fin 2)) (r : Fin 2) :
    (Colouring.current (c + T) r).sources = (c.current r).sources ∆ (T.current 1).sources := by
  have h (x : V) : ((Colouring.current (c + T) r).degree x : ZMod 2) = (c.current r).degree x + (T.current 1).degree x := by
    simp only [Current.degree, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    split
    · exact card_add_colour (c e) (T e) r
    · simp only [Nat.cast_zero, add_zero]
  ext x
  rw [mem_symmDiff, mem_sources_iff, mem_sources_iff, mem_sources_iff, h x]
  generalize ((c.current r).degree x : ZMod 2) = p
  generalize ((T.current 1).degree x : ZMod 2) = q
  revert p q
  decide

/-- The empty set of edges has no boundary. -/
theorem sources_current_zero : (Colouring.current (0 : Colouring m (Fin 2)) 1).sources = ∅ := by
  have h := sources_current_add (0 : Colouring m (Fin 2)) 0 1
  rwa [add_zero, symmDiff_self] at h

private theorem exists_boundary_of_adj {u v : V} (h : m.graph.Adj u v) :
    ∃ T : Colouring m (Fin 2), (T.current 1).sources = {u} ∆ {v} := by
  obtain ⟨hd, hm⟩ := h
  have huv : u ≠ v := fun e => hd (Sym2.mk_isDiag_iff.mpr e)
  refine ⟨Pi.single ⟨s(u, v), hd⟩ (Pi.single ⟨0, hm⟩ 1), ?_⟩
  have hc (e : Bond V) : Colouring.current (Pi.single ⟨s(u, v), hd⟩ (Pi.single ⟨0, hm⟩ 1) : Colouring m (Fin 2)) 1 e =
      if e = ⟨s(u, v), hd⟩ then 1 else 0 := by
    unfold Colouring.current
    split_ifs with he
    · subst he
      rw [Pi.single_eq_same, card_eq_one]
      refine ⟨⟨0, hm⟩, ?_⟩
      ext i
      by_cases hi : i = ⟨0, hm⟩ <;> simp [hi]
    · rw [Pi.single_eq_of_ne he]
      simp
  ext x
  have hdeg : (Colouring.current (Pi.single ⟨s(u, v), hd⟩ (Pi.single ⟨0, hm⟩ 1) : Colouring m (Fin 2)) 1).degree x =
      if x ∈ s(u, v) then 1 else 0 := by
    simp only [Current.degree, hc]
    rw [sum_eq_single ⟨s(u, v), hd⟩ (fun e _ he => by simp [he]) (fun h => absurd (mem_univ _) h)]
    simp
  rw [mem_sources_iff, hdeg, mem_symmDiff, mem_singleton, mem_singleton]
  simp only [Sym2.mem_iff]
  by_cases hu : x = u
  · subst hu; simp [huv]
  · by_cases hv : x = v <;> simp [hu, hv, huv.symm]

/-- **Two sites of one cluster are the boundary of a set of edges** (the edges of a path between them). If `u = v` the boundary is empty. -/
theorem exists_boundary_of_reachable {u v : V} (h : m.graph.Reachable u v) :
    ∃ T : Colouring m (Fin 2), (T.current 1).sources = {u} ∆ {v} := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, by rw [sources_current_zero, symmDiff_self, bot_eq_empty]⟩
  | cons ha _ ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := exists_boundary_of_adj ha
    exact ⟨T' + T, by rw [sources_current_add, hT', hT, symmDiff_assoc, symmDiff_symmDiff_cancel_left]⟩

/-- **Boundaries of edge sets.** If every cluster of `m` contains an even number of the sites in `S`, then `S` is the boundary of a set `T` of edges of `m`. -/
theorem exists_boundary_of_evenOnClusters (S : Finset V) (hS : m.EvenOnClusters S) :
    ∃ T : Colouring m (Fin 2), (T.current 1).sources = S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · exact ⟨0, sources_current_zero⟩
    have hxm : x ∈ m.cluster x ∩ S := mem_inter.mpr ⟨m.self_mem_cluster x, hx⟩
    have hcard : 1 < #(m.cluster x ∩ S) := by
      have h₀ := card_pos.mpr ⟨x, hxm⟩
      obtain ⟨n, hn⟩ := hS x
      omega
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne hcard x
    obtain ⟨hyc, hyS⟩ := mem_inter.mp hy
    have hr : m.graph.Reachable x y := by simpa [Current.cluster] using hyc
    have hsub : ({x, y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hyS)
    obtain ⟨T, hT⟩ := ih (S \ {x, y}) (sdiff_ssubset hsub ⟨x, mem_insert_self _ _⟩) fun z => by
      have hiff : x ∈ m.cluster z ↔ y ∈ m.cluster z := by
        simp only [Current.cluster, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
      rw [← inter_sdiff_assoc]
      by_cases hz : x ∈ m.cluster z
      · rw [card_sdiff_of_subset (insert_subset (mem_inter.mpr ⟨hz, hx⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hiff.mp hz, hyS⟩))),
          card_pair hyx.symm]
        exact (hS z).tsub even_two
      · rw [sdiff_eq_self_of_disjoint]
        · exact hS z
        · rw [disjoint_insert_right, disjoint_singleton_right]
          exact ⟨fun h => hz (mem_inter.mp h).1, fun h => hz (hiff.mpr (mem_inter.mp h).1)⟩
    obtain ⟨T', hT'⟩ := exists_boundary_of_reachable hr
    refine ⟨T + T', ?_⟩
    rw [sources_current_add, hT, hT']
    ext z
    simp only [mem_symmDiff, mem_sdiff, mem_insert, mem_singleton]
    by_cases h₁ : z = x
    · subst h₁; simp [hx, hyx.symm]
    · by_cases h₂ : z = y
      · subst h₂; simp [hyS, hyx]
      · simp [h₁, h₂]

end Phi44Eps.Proofs
