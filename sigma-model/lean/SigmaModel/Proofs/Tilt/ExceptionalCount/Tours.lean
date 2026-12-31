module

public import SigmaModel.Proofs.Hist.WordCount.Lattice

/-!
# Counting connected sets for `TiltExceptionalCount` (P2:L5695–5700)

Use the finite walk enumeration and tour from `HistoryWordCount` to cover
a family of connected sets whose roots belong to a given finite set.
-/

public section

namespace SigmaModel.TiltExceptionalCount

open HistoryWordCount (walks card_walks_le exists_walk mem_walks)

/-- A family of connected sets of size at most `a`, each meeting `roots`, is
bounded by the number of rooted tours of length `2 * a`. -/
theorem card_connected_family_le {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (hrefl : ∀ x, R x x) (hsymm : ∀ ⦃x y⦄, R x y → R y x)
    (nbr : V → Finset V) (hcover : ∀ ⦃x y⦄, R x y → y ∈ nbr x)
    (roots : Finset V) (family : Finset (Finset V)) (a K : ℕ)
    (hdeg : ∀ x, (nbr x).card ≤ K)
    (hfamily : ∀ A ∈ family, A.card ≤ a ∧ ∃ x ∈ roots, x ∈ A ∧
      ∀ y ∈ A, Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ R u v) x y) :
    family.card ≤ roots.card * K ^ (2 * a) := by
  let tours := roots.biUnion fun x => (walks nbr (2 * a) x).image List.toFinset
  have hsub : family ⊆ tours := by
    intro A hA
    obtain ⟨hcard, x, hx, hxA, hreach⟩ := hfamily A hA
    obtain ⟨l, hlen, hchain, hset⟩ := exists_walk R hrefl (fun _ _ h => hsymm h)
      A x hxA hreach hcard
    refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨x :: l, ?_, hset⟩⟩
    rw [← hlen]
    exact mem_walks nbr l x (hchain.imp fun _ _ h => hcover h)
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
      Finset.card_image_le.trans (card_walks_le nbr hdeg _ x))

end SigmaModel.TiltExceptionalCount
