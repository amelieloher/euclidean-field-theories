module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic

/-! # Current restrictions represented by embeddings

The currents in the explored component and in its complement can each be
labelled on a smaller type. Extending by zero preserves their weights and
is injective.
-/

open scoped ENNReal NNReal

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def extendCurrent {V W : Type} (e : W ↪ V) (n : Current W) : Current V :=
  n.embDomain e.sym2Map

noncomputable def restrictCurrent {V W : Type} (e : W ↪ V) (n : Current V) : Current W :=
  n.comapDomain e.sym2Map e.sym2Map.injective.injOn

theorem restrictCurrent_apply {V W : Type} (e : W ↪ V) (n : Current V) (b : Edge W) :
    restrictCurrent e n b = n (b.map e) :=
  Finsupp.comapDomain_apply _ _ _ _

theorem extendCurrent_apply {V W : Type} (e : W ↪ V) (n : Current W) (b : Edge W) :
    extendCurrent e n (b.map e) = n b :=
  Finsupp.embDomain_apply_self e.sym2Map n b

theorem extendCurrent_injective {V W : Type} (e : W ↪ V) :
    Function.Injective (extendCurrent e) :=
  Finsupp.embDomain_injective e.sym2Map

theorem extendCurrent_add {V W : Type} (e : W ↪ V) (n m : Current W) :
    extendCurrent e (n + m) = extendCurrent e n + extendCurrent e m := by
  simp only [extendCurrent, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_add]

theorem extendCurrent_ne_zero_range {V W : Type} (e : W ↪ V) (n : Current W)
    {b : Edge V} (hn : extendCurrent e n b ≠ 0) : ∀ x ∈ b, x ∈ Set.range e := by
  have hb : b ∈ Set.range e.sym2Map := by
    by_contra hb
    exact hn (Finsupp.embDomain_of_notMem_range e.sym2Map n b hb)
  obtain ⟨f, rfl⟩ := hb
  intro x hx
  obtain ⟨y, _, hxy⟩ := Sym2.mem_map.mp hx
  exact ⟨y, hxy⟩

theorem edge_mem_range_iff {V W : Type} (e : W ↪ V) (b : Edge V) :
    b ∈ Set.range e.sym2Map ↔ ∀ x ∈ b, x ∈ Set.range e := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
    exact ⟨y, rfl⟩
  · induction b using Sym2.ind with
    | _ x y =>
      intro h
      obtain ⟨a, rfl⟩ := h x (Sym2.mem_mk_left _ _)
      obtain ⟨b, rfl⟩ := h y (Sym2.mem_mk_right _ _)
      exact ⟨s(a, b), rfl⟩

theorem extend_restrictCurrent {V W : Type} (e : W ↪ V) (n : Current V) :
    (by classical exact ∀ b : Edge V, extendCurrent e (restrictCurrent e n) b =
      if b ∈ Set.range e.sym2Map then n b else 0) := by
  classical
  intro b
  by_cases hb : b ∈ Set.range e.sym2Map
  · rw [ite_eq_left hb]
    obtain ⟨a, rfl⟩ := hb
    rw [show e.sym2Map a = a.map e from rfl, extendCurrent_apply, restrictCurrent_apply]
  · rw [ite_eq_right hb]
    exact Finsupp.embDomain_of_notMem_range e.sym2Map _ _ hb

private theorem extendCurrent_degree {V W : Type} (e : W ↪ V) (n : Current W) (x : V) :
    (by classical exact degree (extendCurrent e n) x =
      if h : x ∈ Set.range e then degree n h.choose else 0) := by
  classical
  simp only [extendCurrent, degree, Finsupp.embDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index_inj e.sym2Map.injective]
  by_cases hx : x ∈ Set.range e
  · rw [dite_eq_left hx]
    apply Finsupp.sum_congr
    intro b _
    have hm : x ∈ b.map e ↔ hx.choose ∈ b := by
      rw [Sym2.mem_map]
      exact ⟨fun ⟨y, hy, he⟩ => e.injective (he.trans hx.choose_spec.symm) ▸ hy,
        fun h => ⟨_, h, hx.choose_spec⟩⟩
    simp only [Function.Embedding.sym2Map_apply, hm, Sym2.isDiag_map e.injective]
  · rw [dite_eq_right hx, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro b _
    have hm : x ∉ b.map e := fun hb => by
      obtain ⟨y, _, hxy⟩ := Sym2.mem_map.mp hb
      exact hx ⟨y, hxy⟩
    simp only [Function.Embedding.sym2Map_apply, hm, false_and, ite_false]

theorem extendCurrent_bondWeight {V W : Type} (e : W ↪ V) (K : Edge V → ℝ≥0)
    (n : Current W) :
    bondWeight K (extendCurrent e n) = bondWeight (fun b => K (b.map e)) n := by
  classical
  unfold extendCurrent bondWeight
  rw [Finsupp.prod_embDomain]
  apply Finset.prod_congr rfl
  intro b _
  simp only [Function.Embedding.sym2Map_apply, Sym2.isDiag_map e.injective]

theorem extendCurrent_sources {V W : Type} (e : W ↪ V)
    (S : Finset W) (n : Current W) :
    IsingSources (S.map e) (extendCurrent e n) ↔ IsingSources S n := by
  classical
  have hdeg (x : W) : degree (extendCurrent e n) (e x) = degree n x := by
    have hx : e x ∈ Set.range e := ⟨x, rfl⟩
    rw [extendCurrent_degree, dite_eq_left hx, e.injective hx.choose_spec]
  constructor
  · intro hn x
    simpa only [hdeg, Finset.mem_map, e.injective.eq_iff, exists_eq_right] using hn (e x)
  · intro hn x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      simpa only [hdeg, Finset.mem_map, e.injective.eq_iff, exists_eq_right] using hn y
    · rw [extendCurrent_degree, dite_eq_right hx]
      simpa [Finset.mem_map] using fun y (_ : y ∈ S) (h : e y = x) => hx ⟨y, h⟩

theorem extendCurrent_weight {V W : Type} [Fintype V] [Fintype W]
    (e : W ↪ V) (S : Finset W) (K : Edge V → ℝ≥0) (n : Current W) :
    isingWeight Finset.univ (S.map e) K (extendCurrent e n) =
      isingWeight Finset.univ S (fun b => K (b.map e)) n := by
  classical
  simp only [isingWeight, Finset.mem_univ, implies_true, ite_true, extendCurrent_sources,
    extendCurrent_bondWeight]

theorem extendCurrent_connected {V W : Type} [Fintype V] [Fintype W]
    (e : W ↪ V) (n : Current W) (x y : W) :
    IsingConnected Finset.univ (extendCurrent e n) (e x) (e y) ↔
      IsingConnected Finset.univ n x y := by
  constructor
  · intro h
    suffices ∀ v, IsingConnected Finset.univ (extendCurrent e n) (e x) v →
      ∃ z, e z = v ∧ IsingConnected Finset.univ n x z by
      obtain ⟨z, hz, hc⟩ := this _ h
      exact e.injective hz ▸ hc
    intro v hv
    induction hv with
    | refl => exact ⟨x, rfl, Relation.ReflTransGen.refl⟩
    | tail _ hstep ih =>
      obtain ⟨z, rfl, hz⟩ := ih
      obtain ⟨z', rfl⟩ := extendCurrent_ne_zero_range e n
        (Nat.ne_of_gt hstep.2.2.2) _ (Sym2.mem_mk_right _ _)
      refine ⟨z', rfl, hz.tail ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, ?_⟩⟩
      · exact fun he => hstep.2.2.1 (congrArg e he)
      · exact (extendCurrent_apply e n s(z, z')) ▸ hstep.2.2.2
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact ih.tail ⟨Finset.mem_univ _, Finset.mem_univ _, e.injective.ne hab.2.2.1,
        (extendCurrent_apply e n s(a, b)).symm ▸ hab.2.2.2⟩

end Phi44.Proofs.GPPSSupport
