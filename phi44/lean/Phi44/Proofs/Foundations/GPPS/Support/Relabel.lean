module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Relabelling the complete-block currents

The source-set ratios in GPPS Proposition 4.3 depend on the numbers of
marks by permutation invariance of the complete block.
-/

open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

private def edgeEquiv {V W : Type} (e : V ≃ W) : Edge V ≃ Edge W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv := Sym2.ind fun _ _ => by simp
  right_inv := Sym2.ind fun _ _ => by simp

private def relabel {V W : Type} (e : V ≃ W) : Current V ≃ Current W :=
  (Finsupp.domCongr (edgeEquiv e)).toEquiv

private theorem relabel_eq_map {V W : Type} (e : V ≃ W) (n : Current V) :
    relabel e n = n.mapDomain (Sym2.map e) :=
  Finsupp.equivMapDomain_eq_mapDomain (edgeEquiv e) n

private theorem degree_relabel {V W : Type} (e : V ≃ W) (n : Current V) (x : V) :
    degree (relabel e n) (e x) = degree n x := by
  classical
  rw [relabel_eq_map]
  unfold degree
  have hi : Function.Injective (Sym2.map e) := (edgeEquiv e).injective
  rw [Finsupp.sum_mapDomain_index_inj hi]
  refine Finsupp.sum_congr fun f _ => ?_
  have hmem : e x ∈ f.map e ↔ x ∈ f := by
    rw [Sym2.mem_map]
    exact ⟨fun ⟨y, hy, hx⟩ => e.injective hx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  simp only [hmem, Sym2.isDiag_map e.injective]

private theorem isingWeight_relabel {V : Type} [Fintype V] (e : Equiv.Perm V)
    (S : Finset V) (K : Edge V → ℝ≥0) (hK : ∀ b, K (b.map e) = K b) (n : Current V) :
    isingWeight Finset.univ (S.map e.toEmbedding) K (relabel e n) =
      isingWeight Finset.univ S K n := by
  classical
  have hs : IsingSources (S.map e.toEmbedding) (relabel e n) ↔ IsingSources S n := by
    have hm (x : V) : e x ∈ S.map e.toEmbedding ↔ x ∈ S := by
      simp only [Finset.mem_map_equiv, e.symm_apply_apply]
    constructor
    · intro h x
      specialize h (e x)
      rwa [degree_relabel, hm] at h
    · intro h x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [degree_relabel, hm]
      exact h y
  have hw : bondWeight K (relabel e n) = bondWeight K n := by
    rw [relabel_eq_map]
    unfold bondWeight
    have hi : Function.Injective (Sym2.map e) := (edgeEquiv e).injective
    rw [Finsupp.prod_mapDomain_index_inj hi]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [hK, Sym2.isDiag_map e.injective]
  simp [isingWeight, hs, hw]

/-- On a complete block the normalization depends only on the source
multiplicity. -/
public theorem blockMass_map {g lam : ℝ} {N : ℕ} (e : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) : blockMass g lam N (S.map e.toEmbedding) = blockMass g lam N S := by
  have hK b : blockCoupling g lam N (b.map e) = blockCoupling g lam N b := by
    simp only [blockCoupling, Sym2.isDiag_map e.injective]
  unfold blockMass
  rw [← (relabel e).tsum_eq]
  simp only [isingWeight_relabel e S (blockCoupling g lam N) hK]

private def asEquivCompl {V : Type} [Fintype V] [DecidableEq V] (S T : Finset V)
    (e : (Sᶜ : Finset V) ≃ (Tᶜ : Finset V)) :
    {x // x ∉ S} ≃ {x // x ∉ T} :=
  (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)).trans
    (e.trans (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))

public theorem blockMass_eq_of_card_eq {g lam : ℝ} {N : ℕ}
    (S T : Finset (Fin N)) (h : S.card = T.card) :
    blockMass g lam N S = blockMass g lam N T := by
  classical
  let eS := Finset.equivOfCardEq h
  let eC := Finset.equivOfCardEq (show (Sᶜ : Finset (Fin N)).card = Tᶜ.card by
    rw [Finset.card_compl, Finset.card_compl, h])
  let e : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr eS (asEquivCompl S T eC)).trans (Equiv.sumCompl (· ∈ T)))
  have he (x : Fin N) (hx : x ∈ S) : e x ∈ T := by
    have hh : e x = (eS ⟨x, hx⟩).val := by
      simp [e, Equiv.sumCompl, hx]
    rw [hh]
    exact (eS ⟨x, hx⟩).property
  have hm : S.map e.toEmbedding = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact he y hy
    · rw [Finset.card_map, h]
  rw [← hm, blockMass_map]

public theorem blockMarks_card {N a k : ℕ} (h : a + k ≤ N) :
    (blockMarks N a k).card = k := by
  let e : Fin k ↪ Fin N :=
    ⟨fun i => ⟨a + i.val, by have := i.isLt; omega⟩,
      fun i j he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  have he : blockMarks N a k = Finset.univ.map e := by
    ext x
    simp only [blockMarks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x.val - a, by omega⟩, Fin.ext (Nat.add_sub_of_le hx)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

public theorem blockMass_eq_marks_card {g lam : ℝ} {N : ℕ} (S : Finset (Fin N)) :
    blockMass g lam N S = blockMass g lam N (blockMarks N 0 S.card) := by
  apply blockMass_eq_of_card_eq
  rw [blockMarks_card (by simpa only [zero_add, Fintype.card_fin] using S.card_le_univ)]

end Phi44.Proofs.GPPSSupport
