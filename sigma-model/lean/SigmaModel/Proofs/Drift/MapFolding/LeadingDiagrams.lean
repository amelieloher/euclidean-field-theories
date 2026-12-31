module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Pairings

/-!
# The leading diagram sizes at L2435

A top derivative of a single vertex uses every slot for an outer direction.
For two quartic vertices in the sextic derivative, every nonzero
centered pairing consists of a single joining covariance.
-/

public section

open Finset
open SigmaModel.Bg

namespace SigmaModel.DriftMapFold

theorem pairing_count_single {J : Type*} [DecidableEq J] {A U : Finset J}
    (hU : U ⊆ A) {π : Finpartition U} (hp : IsPairing π) :
    A.card = (A \ U).card + 2 * π.parts.card := by
  have hcard := card_sdiff_of_subset hU
  have hle := card_le_card hU
  have hπ := WickPairings.even_card hp
  omega

theorem pairing_count_two {J : Type*} [DecidableEq J] {A B U V : Finset J}
    (hAB : Disjoint A B) (hU : U ⊆ A) (hV : V ⊆ B)
    {π : Finpartition (U ∪ V)} (hp : IsPairing π) :
    A.card + B.card = ((A \ U) ∪ (B \ V)).card + 2 * π.parts.card := by
  have hsum := card_union_of_disjoint (hAB.mono hU hV)
  have hA := card_sdiff_of_subset hU
  have hB := card_sdiff_of_subset hV
  have hU' := card_le_card hU
  have hV' := card_le_card hV
  have hL := card_union_of_disjoint (hAB.mono sdiff_subset sdiff_subset)
      (s := A \ U) (t := B \ V)
  have hπ := WickPairings.even_card hp
  omega

@[expose] def pairingLeft {J : Type*} [LinearOrder J] {A : Finset J} (π : Finpartition A)
    (b : π.parts) : J :=
  b.val.min' (π.nonempty_of_mem_parts b.property)

@[expose] def pairingRight {J : Type*} [LinearOrder J] {A : Finset J} (π : Finpartition A)
    (b : π.parts) : J :=
  b.val.max' (π.nonempty_of_mem_parts b.property)

theorem pairingWeight_prod_edges {J κ : Type*} [LinearOrder J] {A : Finset J}
    (π : Finpartition A) (S : Matrix κ κ ℝ) (a : J → κ) :
    pairingWeight S a π = ∏ b : π.parts, S (a (pairingLeft π b)) (a (pairingRight π b)) := by
  unfold pairingWeight
  rw [Finset.prod_subtype _ (fun _ => Iff.rfl)]
  exact Finset.prod_congr rfl fun b _ => dite_eq_left (π.nonempty_of_mem_parts b.property)

theorem pairing_part_two_endpoints {J : Type*} [LinearOrder J] {A : Finset J}
    (π : Finpartition A) (hp : IsPairing π) (b : π.parts) :
    b.val = {pairingLeft π b, pairingRight π b} := by
  obtain ⟨i, j, hij, he⟩ := card_eq_two.mp (hp _ b.property)
  simp only [pairingLeft, pairingRight, he, min'_pair, max'_pair]
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, pair_comm]

/-- A joining block has its left endpoint in the first vertex and its right
endpoint in the second whenever the two label sets are ordered. -/
theorem exists_joining_endpoints {J : Type*} [LinearOrder J] {A B : Finset J}
    (horder : ∀ i ∈ A, ∀ j ∈ B, i < j) (π : Finpartition (A ∪ B)) (hp : IsPairing π)
    (hj : ¬ ∀ b ∈ π.parts, b ⊆ A ∨ b ⊆ B) :
    ∃ b : π.parts, pairingLeft π b ∈ A ∧ pairingRight π b ∈ B := by
  classical
  push Not at hj
  obtain ⟨b, hb, hA, hB⟩ := hj
  let b₀ : π.parts := ⟨b, hb⟩
  let i := pairingLeft π b₀
  let j := pairingRight π b₀
  have h : b = {i, j} := pairing_part_two_endpoints π hp b₀
  have hsub : b ⊆ A ∪ B := π.subset hb
  have hi := mem_union.mp (hsub (show i ∈ b by rw [h]; simp))
  have hj := mem_union.mp (hsub (show j ∈ b by rw [h]; simp))
  have hij : i ≤ j := min'_le_max' _ _
  have hmix : i ∈ A ∧ j ∈ B := by
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · refine (hA ?_).elim
      rw [h]
      exact insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩
    · exact ⟨hi, hj⟩
    · exact ((horder j hj i hi).not_ge hij).elim
    · refine (hB ?_).elim
      rw [h]
      exact insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩
  exact ⟨b₀, hmix⟩

end SigmaModel.DriftMapFold

