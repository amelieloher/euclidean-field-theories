module

public import Phi44.Proofs.Foundations.GPPS.Support.GluedConnectivity
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # The joining vertex lies on marked paths from both components -/

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem cut_onMarkedPath {V : Type} [Fintype V] (A S : Finset V) (n : Current V)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0) (hS : S ⊆ A)
    {x : V} (hx : onMarkedPath (currentGraph n) S x) :
    onMarkedPath (currentGraph (cutCurrent A n)) S x := by
  obtain ⟨u, hu, v, hv, hne, p, hp, hx⟩ := hx
  have ha : ∀ z ∈ p.support, z ∈ A :=
    path_stays_on_side (G := currentGraph n) (↑A) u (fun a b ha hb h => ((Nat.ne_of_gt h.2) (hcut a ha b hb)).elim)
      p hp (hS hu) (hS hv)
  have he (e : Edge V) (h : e ∈ p.edges) : e ∈ (currentGraph (cutCurrent A n)).edgeSet := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
    change (s(a, b) : Edge V) ∈ p.edges at h
    change (currentGraph (cutCurrent A n)).Adj a b
    have hh : (currentGraph n).Adj a b := p.edges_subset_edgeSet h
    exact ⟨hh.1, by
      rw [cutCurrent_edge, ite_eq_left ⟨ha a (p.fst_mem_support_of_mem_edges h),
        ha b (p.snd_mem_support_of_mem_edges h)⟩]
      exact hh.2⟩
  let q := p.transfer (currentGraph (cutCurrent A n)) he
  refine ⟨u, hu, v, hv, hne, q, SimpleGraph.Walk.IsPath.mk' ?_, ?_⟩
  · simpa only [q, SimpleGraph.Walk.support_transfer] using hp.support_nodup
  · simpa only [q, SimpleGraph.Walk.support_transfer] using hx

public theorem glued_onMarkedPath_left {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (n : Current V) {x y : V}
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0) (hS : S ⊆ A)
    (hx : onMarkedPath (currentGraph n) S x) :
    onMarkedPath (currentGraph (gluedCurrent A x y n)) S x :=
  onMarkedPath_map (Function.Embedding.refl V) (fun {_ _} h => currentGraph_add_left _ _ h)
    (fun _ hz => hz) (cut_onMarkedPath A S n hcut hS hx)

public theorem glued_onMarkedPath_right {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (n : Current V) {x y : V}
    (hxS : x ∉ S) (hyS : y ∉ S) (hS : S ⊆ Aᶜ)
    (hcut : ∀ a ∈ A, ∀ b ∉ A, n s(a, b) = 0)
    (hy : onMarkedPath (currentGraph n) S y) :
    onMarkedPath (currentGraph (gluedCurrent A x y n)) S x := by
  let e := (Equiv.swap x y).toEmbedding
  have he ⦃u v : V⦄ (h : (currentGraph (cutCurrent Aᶜ n)).Adj u v) :
      (currentGraph (gluedCurrent A x y n)).Adj (e u) (e v) := by
    have hr : (currentGraph (extendCurrent e (cutCurrent Aᶜ n))).Adj (e u) (e v) :=
      ⟨e.injective.ne h.1, by
        change 0 < extendCurrent e (cutCurrent Aᶜ n) (s(u, v).map e)
        rw [extendCurrent_apply]
        exact h.2⟩
    exact currentGraph_mono (n := extendCurrent e (cutCurrent Aᶜ n))
      (m := gluedCurrent A x y n) (fun b => Nat.le_add_left _ _) hr
  have hs (z : V) (hz : z ∈ S) : e z ∈ S := by
    have hzx : z ≠ x := fun h => hxS (h ▸ hz)
    have hzy : z ≠ y := fun h => hyS (h ▸ hz)
    change Equiv.swap x y z ∈ S
    rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hc (a : V) (ha : a ∈ Aᶜ) (b : V) (hb : b ∉ Aᶜ) : n s(a, b) = 0 :=
    (show (s(b, a) : Edge V) = s(a, b) from Sym2.eq_swap) ▸
      hcut b (by simpa only [Finset.mem_compl, not_not] using hb) a (Finset.mem_compl.mp ha)
  have hp := onMarkedPath_map e he hs (cut_onMarkedPath Aᶜ S n hc hS hy)
  simpa only [e, Equiv.coe_toEmbedding, Equiv.swap_apply_right] using hp

end Phi44.Proofs.GPPSSupport
