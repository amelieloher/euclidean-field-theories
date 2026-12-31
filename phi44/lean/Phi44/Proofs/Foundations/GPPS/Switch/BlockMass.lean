module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Normalizations of the two complete-block marginals

The mass for a prescribed source set depends only on its cardinality. Positivity
eventually follows from the strictly positive even moment in GPPS Lemma 3.26.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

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
private theorem blockMass_map {g lam : ℝ} {N : ℕ} (e : Equiv.Perm (Fin N))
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

private theorem blockMass_eq_of_card_eq {g lam : ℝ} {N : ℕ}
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

private theorem blockMarks_card {N a k : ℕ} (h : a + k ≤ N) :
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

private theorem blockMass_eq_marks_card {g lam : ℝ} {N : ℕ} (S : Finset (Fin N)) :
    blockMass g lam N S = blockMass g lam N (blockMarks N 0 S.card) := by
  apply blockMass_eq_of_card_eq
  rw [blockMarks_card (by simpa only [zero_add, Fintype.card_fin] using S.card_le_univ)]

private theorem evenMoment_pos (h : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {k : ℕ} (hk : Even k) :
    0 < singleMoment g lam k := by
  obtain ⟨hprob, hint, _⟩ := h g hg lam k
  let : IsProbabilityMeasure (singleLaw g lam) := hprob
  have hnull : singleLaw g lam ({0} : Set ℝ) = 0 := by
    rw [singleLaw, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hn : ∀ᵐ x ∂singleLaw g lam, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using hnull
  have hfull : singleLaw g lam (Function.support (fun x : ℝ => x ^ k)) = 1 := by
    have he : Function.support (fun x : ℝ => x ^ k) =ᵐ[singleLaw g lam] Set.univ :=
      eventuallyEqSet_univ.mpr (hn.mono fun _ hx => pow_ne_zero k hx)
    rw [measure_congr he]
    exact measure_univ
  unfold singleMoment
  rw [integral_pos_iff_support_of_nonneg (fun x => hk.pow_nonneg x) hint, hfull]
  exact zero_lt_one


private theorem blockMass_positive_eventually (hb : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {p : ℕ} (hp : Even p) :
    ∀ᶠ N in atTop, 0 < blockMass g lam N (blockMarks N 0 p) := by
  have hm := evenMoment_pos hb hg hp (lam := lam)
  have he := (hb g hg lam p).2.2.2.eventually (Ioi_mem_nhds hm)
  filter_upwards [he] with N hN
  by_contra! hz
  simp [le_antisymm hz bot_le] at hN

/-- Both block masses in Definition 3.33 are eventually positive and finite. -/
public theorem block_marginals_eventually (hb : GPPSBlockMoments.Stmt) {g lam : ℝ}
    (hg : 0 < g) (s t : ℕ) (hs : Even s) (ht : Even t) :
    ∀ᶠ N in atTop, s + t ≤ N ∧ 0 < blockExchange g lam N ∧
      0 < blockMass g lam N (blockMarks N 0 s) ∧
      blockMass g lam N (blockMarks N 0 s) < ⊤ ∧
      0 < blockMass g lam N (blockMarks N s t) ∧
      blockMass g lam N (blockMarks N s t) < ⊤ := by
  filter_upwards [eventually_ge_atTop (s + t), (hb g hg lam s).2.2.1, (hb g hg lam t).2.2.1,
    blockMass_positive_eventually hb (lam := lam) hg hs,
    blockMass_positive_eventually hb (lam := lam) hg ht] with N hN hsN htN hspos htpos
  have he : blockMass g lam N (blockMarks N s t) = blockMass g lam N (blockMarks N 0 t) := by
    rw [blockMass_eq_marks_card (blockMarks N s t), blockMarks_card hN]
  rw [he]
  exact ⟨hN, hsN.2.1, hspos, hsN.2.2.2.2, htpos, htN.2.2.2.2⟩

private theorem relabel_add {V : Type} (e : Equiv.Perm V) (n m : Current V) :
    relabel e (n + m) = relabel e n + relabel e m := by
  simp only [relabel_eq_map, Finsupp.mapDomain_add]

private theorem relabel_apply {V : Type} (e : Equiv.Perm V) (n : Current V) (b : Edge V) :
    relabel e n (b.map e) = n b := by
  rw [relabel_eq_map]
  exact Finsupp.mapDomain_apply_of_injective (f := Sym2.map e) (edgeEquiv e).injective n b

private theorem relabel_connected_forward {V : Type} [Fintype V] (e : Equiv.Perm V)
    (n : Current V) {u v : V} (h : IsingConnected Finset.univ n u v) :
    IsingConnected Finset.univ (relabel e n) (e u) (e v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    refine ih.tail ⟨Finset.mem_univ _, Finset.mem_univ _, e.injective.ne hab.2.2.1, ?_⟩
    change 0 < relabel e n (s(a, b).map e)
    exact (relabel_apply e n s(a, b)).symm ▸ hab.2.2.2

private theorem relabel_connected {V : Type} [Fintype V] (e : Equiv.Perm V)
    (n : Current V) (u v : V) :
    IsingConnected Finset.univ (relabel e n) (e u) (e v) ↔
      IsingConnected Finset.univ n u v := by
  refine ⟨fun h => ?_, relabel_connected_forward e n⟩
  have he : relabel e.symm (relabel e n) = n := by
    ext b
    have hb : (b.map e).map e.symm = b := by induction b using Sym2.ind; simp
    rw [← hb, relabel_apply, relabel_apply, hb]
  simpa only [he, Equiv.symm_apply_apply] using relabel_connected_forward e.symm (relabel e n) h

/-- Atom masses of the complete block can be read using any common permutation
of the microscopic labels. This transports the two source sets and all
connectivity tests on the sum together. -/
public theorem block_atom_sum_permuted {N : ℕ} (g lam : ℝ) (e : Equiv.Perm (Fin N))
    (S T : Finset (Fin N)) (F : (Fin N → Fin N → Prop) → ℝ≥0∞) :
    (∑' (n : Current (Fin N)) (m : Current (Fin N)),
      isingWeight Finset.univ (S.map e.toEmbedding) (blockCoupling g lam N) n *
      isingWeight Finset.univ (T.map e.toEmbedding) (blockCoupling g lam N) m *
      F (fun a b => IsingConnected Finset.univ (n + m) (e a) (e b))) =
    (∑' (n : Current (Fin N)) (m : Current (Fin N)),
      isingWeight Finset.univ S (blockCoupling g lam N) n *
      isingWeight Finset.univ T (blockCoupling g lam N) m *
      F (IsingConnected Finset.univ (n + m))) := by
  classical
  have hK b : blockCoupling g lam N (b.map e) = blockCoupling g lam N b := by
    simp only [blockCoupling, Sym2.isDiag_map e.injective]
  rw [← (relabel e).tsum_eq]
  apply tsum_congr
  intro n
  rw [← (relabel e).tsum_eq]
  apply tsum_congr
  intro m
  rw [isingWeight_relabel e S _ hK, isingWeight_relabel e T _ hK, ← relabel_add]
  congr 1
  apply congrArg F
  funext a b
  exact propext (relabel_connected e (n + m) a b)

end Phi44.Proofs.GPPS.Switch
