module

public import SigmaModel.Statements.Bg.Polymer.TourCount
import SigmaModel.Proofs.Bg.Polymer.Count.Tour
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counts of rooted walks and connected supports

Proves `TourCount.Stmt` for L1096–L1098, L1578–L1580 and L2992 of the paper, and
`ChainCount.Stmt` for L6175–L6189.

The walk enumeration adapts the recursion in the balaban-lean repository,
`Balaban/Polymer/Animals.lean` (Apache-2.0, repository file `LICENSE`), retaining
vertices in walk order.
-/

public section

namespace SigmaModel.Bg

open SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Ordered vertex lists of walks of a fixed length from a given root. -/
private noncomputable def walkLists [G.LocallyFinite] : V → ℕ → Finset (List V)
  | x, 0 => {[x]}
  | x, m + 1 => (G.neighborFinset x).biUnion fun y => (walkLists y m).image (List.cons x)

private theorem card_walkLists_le [G.LocallyFinite] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (m : ℕ) : ∀ x, (walkLists G x m).card ≤ Δ ^ m := by
  induction m with
  | zero => intro x; simp [walkLists]
  | succ m ih =>
    intro x
    rw [walkLists]
    calc
      _ ≤ (G.neighborFinset x).card * Δ ^ m :=
        Finset.card_biUnion_le_card_mul _ _ _ fun y _ => Finset.card_image_le.trans (ih y)
      _ ≤ Δ ^ (m + 1) := by
        rw [card_neighborFinset_eq_degree, pow_succ']
        exact Nat.mul_le_mul_right _ (hΔ x)

private theorem mem_walkLists [G.LocallyFinite] (m : ℕ) : ∀ x w, w ∈ walkLists G x m ↔
    ∃ y, ∃ p : G.Walk x y, p.length = m ∧ p.support = w := by
  induction m with
  | zero =>
    intro x w
    simp only [walkLists, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨x, .nil, rfl, rfl⟩
    · rintro ⟨y, p, hp, rfl⟩
      obtain rfl := Walk.eq_of_length_eq_zero hp
      cases p with
      | nil => rfl
      | cons h q => simp at hp
  | succ m ih =>
    intro x w
    simp only [walkLists, Finset.mem_biUnion, mem_neighborFinset, Finset.mem_image, ih]
    constructor
    · rintro ⟨y, h, _, ⟨z, p, hp, rfl⟩, rfl⟩
      exact ⟨z, .cons h p, by simp [hp], by simp⟩
    · rintro ⟨z, p, hp, rfl⟩
      cases p with
      | nil => simp at hp
      | @cons _ v _ h q => exact ⟨v, h, _, ⟨z, q, by simpa using hp, rfl⟩, by simp⟩

theorem ChainCount.proof : ChainCount.Stmt := by
  intro V G _ Δ hΔ R m
  refine ⟨R.biUnion fun x => walkLists G x m, ?_, ?_⟩
  · intro w
    simp only [Finset.mem_biUnion, mem_walkLists]
  · exact Finset.card_biUnion_le_card_mul _ _ _ fun x _ => card_walkLists_le G hΔ m x

theorem TourCount.proof : TourCount.Stmt := by
  intro V G hfinite Δ hΔ R j
  obtain ⟨W, hW, hcard⟩ := ChainCount.proof G Δ hΔ R (2 * (j - 1))
  let supports := W.image List.toFinset
  refine ⟨supports.filter (fun D =>
    D.card = j ∧ ¬ Disjoint D R ∧ (G.induce (D : Set V)).Connected), ?_, ?_⟩
  · intro D
    rw [Finset.mem_filter]
    refine ⟨And.right, fun hD => ⟨?_, hD⟩⟩
    obtain ⟨x, hxD, hxR⟩ := Finset.not_disjoint_iff.mp hD.2.1
    obtain ⟨p, hlen, hsupp⟩ := SupportTour.proof G D x hxD hD.2.2
    exact Finset.mem_image.mpr ⟨p.support,
      (hW _).mpr ⟨x, hxR, x, p, hD.1 ▸ hlen, rfl⟩, hsupp⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hcard)

end SigmaModel.Bg
