module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
public import Phi44.Proofs.Foundations.GPPS.Support.Cut

/-! # The cut exposed by exploring a marked component

In GPPS Lemma 4.6 the first pair's component is removed before the
remaining marks are paired. The sum of the two currents determines
the component, and both currents have zero counts across its cut.
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def component {V : Type} [Fintype V] (n : Current V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (IsingConnected Finset.univ n x)

theorem mem_component {V : Type} [Fintype V] {n : Current V} {x y : V} :
    y ∈ component n x ↔ IsingConnected Finset.univ n x y := by
  classical
  simp [component]

theorem component_noCross {V : Type} [Fintype V] {n : Current V} {x u v : V}
    (hu : u ∈ component n x) (hv : v ∉ component n x) : n s(u, v) = 0 := by
  by_contra hn
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  exact hv (mem_component.mpr (Relation.ReflTransGen.tail (mem_component.mp hu)
    ⟨Finset.mem_univ _, Finset.mem_univ _, huv, Nat.pos_of_ne_zero hn⟩))

theorem component_noCross_parts {V : Type} [Fintype V] (n m : Current V) (x : V) :
    ∀ u ∈ component (n + m) x, ∀ v ∉ component (n + m) x,
      n s(u, v) = 0 ∧ m s(u, v) = 0 := by
  intro u hu v hv
  have hh := component_noCross hu hv
  exact Nat.add_eq_zero_iff.mp hh

end Phi44.Proofs.GPPSSupport
