module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Card

/-! # Invariance of a local tangling law under renumbering within each colour -/

open Filter
open scoped ENNReal NNReal Topology Classical

namespace Phi44.Proofs.GPPSLimit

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

private def asEquivCompl {V : Type} [Fintype V] [DecidableEq V] (S T : Finset V)
    (e : (Sᶜ : Finset V) ≃ (Tᶜ : Finset V)) :
    {x // x ∉ S} ≃ {x // x ∉ T} :=
  (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)).trans
    (e.trans (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))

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
private theorem block_atom_sum_permuted {N : ℕ} (g lam : ℝ) (e : Equiv.Perm (Fin N))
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

private noncomputable def imageEquiv {I X : Type} [Fintype I] [DecidableEq X] (f : I ↪ X) :
    I ≃ ((Finset.univ : Finset I).map f) :=
  Equiv.ofBijective (fun i => ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),
      fun ⟨_, h⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
        exact ⟨i, rfl⟩⟩

private theorem exists_perm {I X : Type} [Fintype I] [Fintype X] (f g : I ↪ X) :
    ∃ e : Equiv.Perm X, ∀ i, e (f i) = g i := by
  classical
  let S := (Finset.univ : Finset I).map f
  let T := (Finset.univ : Finset I).map g
  let eS : S ≃ T := (imageEquiv f).symm.trans (imageEquiv g)
  let eC := Finset.equivOfCardEq (show (Sᶜ : Finset X).card = Tᶜ.card by
    rw [Finset.card_compl, Finset.card_compl]
    simp [S, T])
  let e : Equiv.Perm X := (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr eS (asEquivCompl S T eC)).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, fun i => ?_⟩
  have hi : f i ∈ S := (imageEquiv f i).property
  have he : eS ⟨f i, hi⟩ = imageEquiv g i := by
    change imageEquiv g ((imageEquiv f).symm (imageEquiv f i)) = _
    rw [Equiv.symm_apply_apply]
  dsimp only [e, Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos hi]
  change ((eS ⟨f i, hi⟩).val) = g i
  rw [he]
  rfl

private def mark {s t N : ℕ} (h : s + t ≤ N) (i : Fin s ⊕ Fin t) : Fin N :=
  ⟨markIndex i, by cases i <;> simp only [markIndex, Sum.elim_inl, Sum.elim_inr] <;> omega⟩

private theorem mark_injective {s t N : ℕ} (h : s + t ≤ N) :
    Function.Injective (mark h) := by
  intro i j hij
  have he := congrArg Fin.val hij
  change markIndex i = markIndex j at he
  cases i <;> cases j <;> simp only [markIndex, Sum.elim_inl, Sum.elim_inr] at he
  · exact congrArg Sum.inl (Fin.ext he)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private theorem first_marks_of_mark {N s t : ℕ} (h : s + t ≤ N) (j : Fin N) :
    j ∈ blockMarks N 0 s ↔ ∃ i : Fin s, mark h (.inl i) = j := by
  simp only [blockMarks, Finset.mem_filter, Finset.mem_univ, true_and, zero_le, zero_add]
  exact ⟨fun hj => ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩

private theorem second_marks_of_mark {N s t : ℕ} (h : s + t ≤ N) (j : Fin N) :
    j ∈ blockMarks N s t ↔ ∃ i : Fin t, mark h (.inr i) = j := by
  simp only [blockMarks, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    exact ⟨⟨j.val - s, by omega⟩, Fin.ext (by change s + (j.val - s) = j.val; omega)⟩
  · rintro ⟨i, rfl⟩
    change s ≤ s + i.val ∧ s + i.val < s + t
    omega

private theorem blockTanglingMass_colour_permutation {N s t : ℕ} (h : s + t ≤ N)
    (g lam : ℝ) (σ : Equiv.Perm (Fin s)) (τ : Equiv.Perm (Fin t)) (p : LocalTangling s t) :
    blockTanglingMass g lam N s t (fun i j => p (Equiv.sumCongr σ τ i) (Equiv.sumCongr σ τ j)) =
      blockTanglingMass g lam N s t p := by
  classical
  let r := Equiv.sumCongr σ τ
  let f : Fin s ⊕ Fin t ↪ Fin N := ⟨mark h, mark_injective h⟩
  obtain ⟨e, he⟩ := exists_perm f (r.symm.toEmbedding.trans f)
  have he' (i : Fin s ⊕ Fin t) : e (mark h i) = mark h (r.symm i) := he i
  have hS : (blockMarks N 0 s).map e.toEmbedding = blockMarks N 0 s := by
    ext x
    simp only [Finset.mem_map, first_marks_of_mark (t := t) h, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ.symm i, (he' (.inl i)).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨mark h (.inl (σ i)), ⟨σ i, rfl⟩, ?_⟩
      simpa [r] using he' (.inl (σ i))
  have hT : (blockMarks N s t).map e.toEmbedding = blockMarks N s t := by
    ext x
    simp only [Finset.mem_map, second_marks_of_mark h, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨τ.symm i, (he' (.inr i)).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨mark h (.inr (τ i)), ⟨τ i, rfl⟩, ?_⟩
      simpa [r] using he' (.inr (τ i))
  let F (R : Fin N → Fin N → Prop) : ℝ≥0∞ :=
    if ∀ i j : Fin s ⊕ Fin t, p i j = true ↔ R (mark h i) (mark h j) then 1 else 0
  have hsum := block_atom_sum_permuted g lam e (blockMarks N 0 s) (blockMarks N s t) F
  rw [hS, hT] at hsum
  unfold blockTanglingMass
  congr 1
  trans ∑' (n : Current (Fin N)) (m : Current (Fin N)),
    isingWeight Finset.univ (blockMarks N 0 s) (blockCoupling g lam N) n *
    isingWeight Finset.univ (blockMarks N s t) (blockCoupling g lam N) m *
    F (fun a b => IsingConnected Finset.univ (n + m) (e a) (e b))
  · apply tsum_congr fun n => tsum_congr fun m => ?_
    have ht :
        (∀ (i j : Fin s ⊕ Fin t) (u v : Fin N), u.val = markIndex i → v.val = markIndex j →
          (p (r i) (r j) = true ↔ IsingConnected Finset.univ (n + m) u v)) ↔
        (∀ i j : Fin s ⊕ Fin t, p i j = true ↔ IsingConnected Finset.univ (n + m)
          (e (mark h i)) (e (mark h j))) := by
      constructor
      · intro hp i j
        rw [he', he']
        simpa only [Equiv.apply_symm_apply] using hp (r.symm i) (r.symm j)
          (mark h (r.symm i)) (mark h (r.symm j)) rfl rfl
      · intro hp i j u v hu hv
        rw [show u = mark h i from Fin.ext hu, show v = mark h j from Fin.ext hv]
        simpa only [he', Equiv.symm_apply_apply] using hp (r i) (r j)
    by_cases htest : ∀ i j : Fin s ⊕ Fin t, p i j = true ↔ IsingConnected Finset.univ (n + m)
        (e (mark h i)) (e (mark h j))
    · have htest' := ht.mpr htest
      change (if (∀ (i j : Fin s ⊕ Fin t) (u v : Fin N), u.val = markIndex i → v.val = markIndex j →
        (p (r i) (r j) = true ↔ IsingConnected Finset.univ (n + m) u v)) then _ else 0) = _
      rw [ite_eq_left htest']
      unfold F
      rw [ite_eq_left htest, mul_one]
    · have htest' := (not_congr ht).mpr htest
      change (if (∀ (i j : Fin s ⊕ Fin t) (u v : Fin N), u.val = markIndex i → v.val = markIndex j →
        (p (r i) (r j) = true ↔ IsingConnected Finset.univ (n + m) u v)) then _ else 0) = _
      rw [ite_eq_right htest']
      unfold F
      rw [ite_eq_right htest, mul_zero]
  · rw [hsum]
    apply tsum_congr fun n => tsum_congr fun m => ?_
    have ht : (∀ (i j : Fin s ⊕ Fin t) (u v : Fin N), u.val = markIndex i → v.val = markIndex j →
        (p i j = true ↔ IsingConnected Finset.univ (n + m) u v)) ↔
      (∀ i j : Fin s ⊕ Fin t, p i j = true ↔ IsingConnected Finset.univ (n + m) (mark h i) (mark h j)) := by
      constructor
      · exact fun hp i j => hp i j (mark h i) (mark h j) rfl rfl
      · intro hp i j u v hu hv
        rw [show u = mark h i from Fin.ext hu, show v = mark h j from Fin.ext hv]
        exact hp i j
    simp only [F, ht]
    split_ifs <;> simp only [mul_zero, mul_one]

/-- Every simultaneous block limit inherits invariance under permutations
of the labels within each colour from the finite complete blocks. -/
public theorem tangling_family_colour_permutation {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) {s t : ℕ} (hs : Even s) (ht : Even t)
    (σ : Equiv.Perm (Fin s)) (τ : Equiv.Perm (Fin t)) (p : LocalTangling s t) :
    ρ s t (fun i j => p (Equiv.sumCongr σ τ i) (Equiv.sumCongr σ τ j)) = ρ s t p := by
  obtain ⟨seq, _, h⟩ := hρ
  obtain ⟨_, _, hN, hp⟩ := h s t hs ht
  apply tendsto_nhds_unique (hp _)
  apply (hp p).congr'
  filter_upwards [hN] with k hk
  exact (blockTanglingMass_colour_permutation hk.1 g lam σ τ p).symm

end Phi44.Proofs.GPPSLimit
