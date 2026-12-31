module

public import Phi44.Proofs.Foundations.GPPS.Support.MergerCandidates
import Phi44.Proofs.Foundations.GPPS.Support.GlueRecovery
import Phi44.Proofs.Foundations.GPPS.Support.FiberBound
import Mathlib.Data.Finset.Powerset

/-! # The finite-to-one joining map in GPPS Lemma 4.7

The output identifies the joining vertex. For each vacated label, the
preimage is determined by the allocation of its occupied neighbors at
the joining vertex. The degree bound on the chosen vertices makes this
allocation cost independent of the block size.
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

@[ext] structure Joining {α : Type} [Fintype α] {N : ℕ}
    (e : α ↪ Fin N) (r : α → α → Prop) (i j : α) (D : ℕ) where
  q : CurrentPair (Fin N)
  x : Fin N
  y : Fin N
  realizes : realizesClasses e r q
  diagonalZero : ∀ z, q.1 s(z, z) = 0 ∧ q.2 s(z, z) = 0
  leftChoice : x ∈ joinChoices q (markedVertices e) (markedClass e r i) D
  rightChoice : y ∈ joinChoices q (markedVertices e) (markedClass e r j) D

namespace Joining

variable {α : Type} [Fintype α] {N : ℕ} {e : α ↪ Fin N} {r : α → α → Prop}
    {i j : α} {D : ℕ}

noncomputable def glued (a : Joining e r i j D) : CurrentPair (Fin N) :=
  gluedPair (component (a.q.1 + a.q.2) a.x) a.x a.y a.q

private theorem join_facts (he : Equivalence r) (hij : ¬ r i j) (a : Joining e r i j D) :
    a.y ∉ component (a.q.1 + a.q.2) a.x ∧
      onMarkedPath (currentGraph (a.glued.1 + a.glued.2)) (markedClass e r i) a.x ∧
      onMarkedPath (currentGraph (a.glued.1 + a.glued.2)) (markedClass e r j) a.x ∧
      ∀ z, onMarkedPath (currentGraph (a.glued.1 + a.glued.2)) (markedClass e r i) z →
        onMarkedPath (currentGraph (a.glued.1 + a.glued.2)) (markedClass e r j) z → z = a.x :=
  gluedPair_join_paths he hij a.realizes (mem_joinChoices.mp a.leftChoice).2.2
    (mem_joinChoices.mp a.rightChoice).2.2 (mem_joinChoices.mp a.leftChoice).1
    (mem_joinChoices.mp a.rightChoice).1

theorem glued_realizes (he : Equivalence r) (hij : ¬ r i j) (a : Joining e r i j D) :
    realizesClasses e (mergedClasses r i j) a.glued :=
  gluedPair_realizes he hij a.realizes (mem_joinChoices.mp a.leftChoice).2.2
    (mem_joinChoices.mp a.rightChoice).2.2 (mem_joinChoices.mp a.leftChoice).1
    (mem_joinChoices.mp a.rightChoice).1

theorem weight_le (he : Equivalence r) (hij : ¬ r i j) (g lam : ℝ) (a : Joining e r i j D) :
    pairWeight (markedVertices e) ∅ (blockCoupling g lam N) a.q ≤
      pairWeight (markedVertices e) ∅ (blockCoupling g lam N) a.glued :=
  gluedPair_weight_le g lam _ _ a.q (join_facts he hij a).1 (mem_joinChoices.mp a.leftChoice).1
    (mem_joinChoices.mp a.rightChoice).1 (component_noCross_parts a.q.1 a.q.2 a.x)

theorem fiber_embedding (he : Equivalence r) (hij : ¬ r i j) (q : CurrentPair (Fin N)) :
    Nonempty ({a : Joining e r i j D // a.glued = q} ↪ Fin (N * 2 ^ (2 * D))) := by
  classical
  let X := {a : Joining e r i j D // a.glued = q}
  by_cases h : Nonempty X
  · let a₀ := h.some
    let x := a₀.val.x
    let n := q.1 + q.2
    let J := occupiedNeighbors n x
    have hX (a : X) : a.val.x = x := by
      have ha := join_facts he hij a.val
      have ha₀ := join_facts he hij a₀.val
      rw [a.property] at ha
      rw [a₀.property] at ha₀
      exact ha₀.2.2.2 a.val.x ha.2.1 ha.2.2.1
    have hsub (a : X) : occupiedNeighbors (a.val.q.1 + a.val.q.2) a.val.y ⊆ J := by
      have hx : a.val.x ∈ component (a.val.q.1 + a.val.q.2) a.val.x :=
        mem_component.mpr Relation.ReflTransGen.refl
      have hy := (join_facts he hij a.val).1
      have hh := gluedPair_neighbor_subset _ a.val.q hx hy
        (fun _ ha _ hb => component_noCross ha hb)
      change _ ⊆ occupiedNeighbors (a.val.glued.1 + a.val.glued.2) a.val.x at hh
      rw [a.property, hX a] at hh
      exact hh
    let f : X → Fin N × (J.powerset : Finset (Finset (Fin N))) :=
      fun a => ⟨a.val.y, ⟨_, Finset.mem_powerset.mpr (hsub a)⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hy : a.val.y = b.val.y := congrArg Prod.fst hab
      have hx : a.val.x = b.val.x := (hX a).trans (hX b).symm
      have hCode : occupiedNeighbors (a.val.q.1 + a.val.q.2) a.val.y =
          occupiedNeighbors (b.val.q.1 + b.val.q.2) a.val.y := by
        have h' := congrArg (fun c : Fin N × (J.powerset : Finset (Finset (Fin N))) => c.2.val) hab
        change occupiedNeighbors (a.val.q.1 + a.val.q.2) a.val.y =
          occupiedNeighbors (b.val.q.1 + b.val.q.2) b.val.y at h'
        rwa [← hy] at h'
      have hEq : a.val.glued = b.val.glued := a.property.trans b.property.symm
      have hq : a.val.q = b.val.q := by
        let A := component (a.val.q.1 + a.val.q.2) a.val.x
        let B := component (b.val.q.1 + b.val.q.2) b.val.x
        have ha : a.val.x ∈ A := mem_component.mpr Relation.ReflTransGen.refl
        have hb : a.val.x ∈ B := hx.symm ▸ mem_component.mpr Relation.ReflTransGen.refl
        have haya : a.val.y ∉ A := (join_facts he hij a.val).1
        have hayb : a.val.y ∉ B := hy.symm ▸ (join_facts he hij b.val).1
        have hEq' : gluedPair A a.val.x a.val.y a.val.q =
            gluedPair B a.val.x a.val.y b.val.q := by
          calc
            _ = a.val.glued := rfl
            _ = b.val.glued := hEq
            _ = _ := by rw [hx, hy]; rfl
        exact gluedPair_recover A B ha haya hb hayb
          (component_noCross_parts _ _ a.val.x) (component_noCross_parts _ _ b.val.x)
          a.val.diagonalZero b.val.diagonalZero hEq' hCode
      exact Subtype.ext (Joining.ext hq hx hy)
    have hJ : J.card ≤ 2 * D := by
      have hh := occupiedNeighbors_card_le_degree n x
      have ha : a₀.val.x ∈ component (a₀.val.q.1 + a₀.val.q.2) a₀.val.x :=
        mem_component.mpr Relation.ReflTransGen.refl
      have hb := (join_facts he hij a₀.val).1
      have hdeg := gluedCurrent_degree _ (a₀.val.q.1 + a₀.val.q.2) ha hb
        (fun _ hu _ hv => component_noCross hu hv)
      have hd : degree n x ≤ 2 * D := by
        have hh' := congrArg (fun q' : CurrentPair (Fin N) => degree (q'.1 + q'.2) a₀.val.x)
          a₀.property
        change degree (a₀.val.glued.1 + a₀.val.glued.2) a₀.val.x = degree n x at hh'
        rw [← hh', glued, gluedPair_add, hdeg, two_mul]
        exact Nat.add_le_add (mem_joinChoices.mp a₀.val.leftChoice).2.1
          (mem_joinChoices.mp a₀.val.rightChoice).2.1
      exact hh.trans hd
    apply fiber_embedding_of_card (⟨f, hf⟩ : X ↪ Fin N × (J.powerset : Finset (Finset (Fin N))))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Finset.card_powerset]
    exact Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide) hJ)
  · exact ⟨⟨fun a => (h ⟨a⟩).elim, fun a _ _ => (h ⟨a⟩).elim⟩⟩

end Joining

end Phi44.Proofs.GPPSSupport
