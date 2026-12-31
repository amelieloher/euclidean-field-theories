module

public import Phi44.Proofs.Foundations.GPPS.Support.ComponentGlue
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Simple paths in the support of a current

A path meeting both sides of a separation must traverse the common
vertex. A simple path with both endpoints on one side stays on that
side, since otherwise it would traverse the common vertex twice.
-/

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

def currentGraph {V : Type} (n : Current V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ 0 < n s(x, y)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, (show (s(x, y) : Edge V) = s(y, x) from Sym2.eq_swap) ▸ h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem reachable_currentGraph {V : Type} [Fintype V] (n : Current V) (x y : V) :
    (currentGraph n).Reachable x y ↔ IsingConnected Finset.univ n x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  simp only [currentGraph, IsingConnected, Finset.mem_univ, true_and]

theorem currentGraph_mono {V : Type} {n m : Current V} (h : ∀ b, n b ≤ m b) :
    currentGraph n ≤ currentGraph m := fun _ _ hab => ⟨hab.1, hab.2.trans_le (h _)⟩

theorem currentGraph_add_left {V : Type} (n m : Current V) :
    currentGraph n ≤ currentGraph (n + m) :=
  currentGraph_mono fun b => Nat.le_add_right (n b) (m b)

theorem walk_mem_component {V : Type} [Fintype V] {n : Current V} {x y : V}
    (p : (currentGraph n).Walk x y) {z : V} (hz : z ∈ p.support) :
    z ∈ component n x := by
  obtain ⟨q, r, _⟩ := p.mem_support_iff_exists_append.mp hz
  exact mem_component.mpr ((reachable_currentGraph n x z).mp q.reachable)

private theorem side_crossing_mem {V : Type} {G : SimpleGraph V} (A : Set V) (x : V)
    (hcut : ∀ u v, u ∈ A → v ∉ A → G.Adj u v → u = x) {u v : V}
    (p : G.Walk u v) (hu : u ∉ A) (hv : v ∈ A) :
    x ∈ p.support := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons u w v h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    by_cases hw : w ∈ A
    · have hEq : w = x := hcut w u hw hu h.symm
      exact Or.inr (hEq ▸ p.start_mem_support)
    · exact Or.inr (ih hw hv)

/-- A simple path between vertices on one side of a cut cannot exit and
enter through the same vertex. -/
theorem path_stays_on_side {V : Type} {G : SimpleGraph V} (A : Set V) (x : V)
    (hcut : ∀ u v, u ∈ A → v ∉ A → G.Adj u v → u = x) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hu : u ∈ A) (hv : v ∈ A) :
    ∀ z ∈ p.support, z ∈ A := by
  induction p with
  | nil =>
    intro z hz
    simpa using (SimpleGraph.Walk.mem_support_nil_iff.mp hz) ▸ hu
  | @cons u w v h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · have hw : w ∈ A := by
        by_contra hn
        have hEq : u = x := hcut u w hu hn h
        have hs : x ∈ p.support := side_crossing_mem A x hcut p hn hv
        exact (List.nodup_cons.mp hp.support_nodup).1 (hEq.symm ▸ hs)
      exact ih hp.of_cons hw hv z hz

end Phi44.Proofs.GPPSSupport
