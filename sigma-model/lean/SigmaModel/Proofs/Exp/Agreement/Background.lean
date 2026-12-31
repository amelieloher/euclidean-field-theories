module

public import SigmaModel.Proofs.Exp.Agreement.Selections
public import SigmaModel.Proofs.Exp.Agreement.Reindex

/-! Transport of the background logarithm with its full and low order tupleSelectors (L1680–L1684,
L1712, L1752). -/

public section

open scoped Classical

namespace SigmaModel.OutputAgreement

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

theorem graph_sites_subset {Y Λ : Type} [AddCommGroup Y] (S : Selections 𝕜 n Y Λ)
    (T : Periods Y) (C : Finset Λ) : T.sites (S.graph T C) ⊆ S.support C := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  intro x hx
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image, Selections.graph,
    Finset.mem_biUnion] at hx
  rcases hx with ⟨e, ⟨l, hl, he⟩, rfl⟩ | ⟨e, ⟨l, hl, he⟩, rfl⟩
  all_goals
    simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true] at he
    exact Finset.mem_biUnion.mpr ⟨l, hl, by tauto⟩

theorem tuple_graph_sites_subset {Y Λ : Type} [AddCommGroup Y]
    (S : Selections 𝕜 n Y Λ) (T : Periods Y) (c : Tuple (Finset Λ)) :
    T.sites (S.tupleGraphOf T c) ⊆ S.tupleSupp c := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  intro x hx
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image, Selections.tupleGraphOf,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨e, ⟨i, he⟩, rfl⟩ | ⟨e, ⟨i, he⟩, rfl⟩
  all_goals
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, graph_sites_subset S T (c.2 i) ?_⟩
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
    first | exact Or.inl ⟨e, he, rfl⟩ | exact Or.inr ⟨e, he, rfl⟩

variable {X : StepOn 𝕜 n G G'} {B : StepOn 𝕜 n Lattice Lattice} {P : Finset Lattice}
  (h : LocalLift X B P)

private noncomputable abbrev bTuple (c : Tuple (BoundedSelection B.selections P)) :=
  tupleMap Subtype.val c

private noncomputable abbrev xTuple (c : Tuple (BoundedSelection B.selections P)) :=
  tupleMap (Subtype.val ∘ h.equiv) c

private theorem tuple_support (c : Tuple (BoundedSelection B.selections P)) :
    X.selections.tupleSupp (xTuple h c) =
      (B.selections.tupleSupp (bTuple c)).image X.T'.proj := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  simp only [Selections.tupleSupp, tupleSupport, xTuple, bTuple, tupleMap, Function.comp_apply,
    Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun i _ => h.support_equiv (c.2 i)

private theorem tuple_graph (c : Tuple (BoundedSelection B.selections P)) :
    X.selections.tupleGraphOf X.T' (xTuple h c) =
      (B.selections.tupleGraphOf B.T' (bTuple c)).image X.T'.projEdge := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  simp only [Selections.tupleGraphOf, xTuple, bTuple, tupleMap, Function.comp_apply,
    Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun i _ => h.graph (c.2 i)

private theorem tuple_supp_subset (c : Tuple (BoundedSelection B.selections P)) :
    B.selections.tupleSupp (bTuple c) ⊆ P := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  exact (c.2 i).property.2 hi

private theorem tuple_weight (c : Tuple (BoundedSelection B.selections P))
    (V : Config G' n) :
    X.selections.tupleWeight (xTuple h c) V =
      B.selections.tupleWeight (bTuple c) (fun x => V (X.T'.proj x)) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have hg : tupleGraph X.selections.support (xTuple h c) =
      tupleGraph B.selections.support (bTuple c) := by
    change overlapGraph (fun i => X.selections.support (h.equiv (c.2 i)).val) =
      overlapGraph (fun i => B.selections.support (c.2 i).val)
    ext i j
    simp only [overlapGraph, SimpleGraph.fromRel_adj]
    rw [h.support_equiv (c.2 i), h.support_equiv (c.2 j),
      ← InitialHalf.disjoint_image_iff _ h.inj (c.2 i).property.2 (c.2 j).property.2,
      ← InitialHalf.disjoint_image_iff _ h.inj (c.2 j).property.2 (c.2 i).property.2]
  unfold Selections.tupleWeight
  rw [hg]
  congr 1
  exact Finset.prod_congr rfl fun i _ => h.weight (c.2 i) V

private theorem tuple_anchor (c : Tuple (BoundedSelection B.selections P))
    {o : Lattice} (ho : o ∈ P) :
    X.selections.tupleAnchor (xTuple h c) (X.T'.proj o) =
      B.selections.tupleAnchor (bTuple c) o := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  simp only [Selections.tupleAnchor, xTuple, bTuple, tupleMap, Function.comp_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => h.anchor (c.2 i) ho
  · exact Finset.sum_congr rfl fun i _ => by exact_mod_cast h.card (c.2 i)

private theorem tuple_order (c : Tuple (BoundedSelection B.selections P)) :
    X.selections.tupleOrder (xTuple h c) = B.selections.tupleOrder (bTuple c) := by
  exact Finset.sum_congr rfl fun i _ => h.order (c.2 i)

/-- Keep every tuple, or only those of order below six. -/
def tupleSelector {Y Λ : Type} [AddCommGroup Y] (S : Selections 𝕜 n Y Λ)
    (low : Bool) (c : Tuple (Finset Λ)) : Prop :=
  low = true → S.tupleOrder c < 6

private theorem summand_transport (low : Bool) {Q : Finset Lattice} (hQ : Q ⊆ P)
    {E : Finset (EdgeOf Lattice)} (hE : B.T'.sites E ⊆ Q)
    {o : Lattice} (ho : o ∈ P) (V : Config G' n)
    (c : Tuple (BoundedSelection B.selections P)) :
    X.selections.smoothSummand X.T' (tupleSelector X.selections low) (X.T'.proj o)
      (Q.image X.T'.proj) (E.image X.T'.projEdge) (xTuple h c) V =
    B.selections.smoothSummand B.T' (tupleSelector B.selections low) o Q E (bTuple c)
      (fun x => V (X.T'.proj x)) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have hs : X.selections.tupleSupp (xTuple h c) = Q.image X.T'.proj ↔
      B.selections.tupleSupp (bTuple c) = Q := by
    rw [tuple_support h c]
    exact Finset.image_eq_image_iff_of_injOn h.inj (tuple_supp_subset c) hQ
  have hi : Set.InjOn X.T'.projEdge {e : EdgeOf Lattice | e.1 ∈ P} :=
    fun e he f hf heq => Prod.ext (h.inj he hf (congrArg Prod.fst heq))
      (congrArg (fun e : EdgeOf G' => e.2) heq)
  have hg : X.selections.tupleGraphOf X.T' (xTuple h c) = E.image X.T'.projEdge ↔
      B.selections.tupleGraphOf B.T' (bTuple c) = E := by
    rw [tuple_graph h c]
    constructor
    · intro he
      apply finset_image_eq hi _ _ he
      · intro e he
        exact tuple_supp_subset c (tuple_graph_sites_subset _ _ _ (by
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))
      · intro e he
        exact hQ (hE (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))
    · exact congrArg (Finset.image X.T'.projEdge)
  have hb : (∀ i, X.selections.IsBase ((xTuple h c).2 i)) ↔
      ∀ i, B.selections.IsBase ((bTuple c).2 i) :=
    forall_congr' fun i => h.base (c.2 i)
  unfold Selections.smoothSummand tupleSelector
  simp only [hb, hs, hg, tuple_order h c, tuple_anchor h c ho, tuple_weight h c V]
  split_ifs <;> rfl

private theorem summand_support {Y Λ : Type} [AddCommGroup Y]
    (S : Selections 𝕜 n Y Λ) (T : Periods Y) (low : Bool) (o : Y) (P : Finset Y)
    (E : Finset (EdgeOf Y)) (V : Config Y n) (c : Tuple (Finset Λ))
    (hc : S.smoothSummand T (tupleSelector S low) o P E c V ≠ 0) :
    ∀ i, S.valid (c.2 i) ∧ S.support (c.2 i) ⊆ P := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  unfold Selections.smoothSummand at hc
  split_ifs at hc with ht
  · intro i
    exact ⟨(ht.1 i).2.1, fun x hx => ht.2.2.1 ▸
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩⟩
  · exact (hc rfl).elim

include h in
theorem LocalLift.smooth (low : Bool) {Q : Finset Lattice} (hQ : Q ⊆ P)
    {E : Finset (EdgeOf Lattice)} (hE : B.T'.sites E ⊆ Q)
    {o : Lattice} (ho : o ∈ P) (V : Config G' n) :
    X.selections.smoothPart X.T' X.u' (tupleSelector X.selections low) (X.T'.proj o)
      (Q.image X.T'.proj) (E.image X.T'.projEdge) V =
    B.selections.smoothPart B.T' B.u' (tupleSelector B.selections low) o Q E
      (fun x => V (X.T'.proj x)) := by
  let _ : DecidableEq Lattice := Classical.decEq _
  classical
  have hguard : (∀ f ∈ E.image X.T'.projEdge, ‖X.T'.diff V f‖ < 4 * X.u') ↔
      ∀ f ∈ E, ‖B.T'.diff (fun x => V (X.T'.proj x)) f‖ < 4 * B.u' := by
    rw [h.plane.2, h.threshold, Finset.forall_mem_image]
    simp only [Periods.diff_periodic]
  unfold Selections.smoothPart
  simp only [hguard]
  split_ifs
  · congr 1
    symm
    apply tsum_tuple_equiv h.equiv
    · intro c hc i
      have hh := summand_support _ _ _ _ _ _ _ c hc i
      exact ⟨hh.1, hh.2.trans hQ⟩
    · intro c hc i
      have hh := summand_support _ _ _ _ _ _ _ c hc i
      exact ⟨hh.1, hh.2.trans (Finset.image_subset_image hQ)⟩
    · intro c
      exact (summand_transport h low hQ hE ho V c).symm
  · rfl

include h in
theorem LocalLift.smoothOut {Q : Finset Lattice} (hQ : Q ⊆ P)
    {E : Finset (EdgeOf Lattice)} (hE : B.T'.sites E ⊆ Q)
    {o : Lattice} (ho : o ∈ P) (V : Config G' n) :
    X.smoothOut (X.T'.proj o) (Q.image X.T'.proj) (E.image X.T'.projEdge) V =
      B.smoothOut o Q E (fun x => V (X.T'.proj x)) := by
  have hh := h.smooth false hQ hE ho V
  have hsel {Y Λ : Type} [AddCommGroup Y] (S : Selections 𝕜 n Y Λ) :
      tupleSelector S false = (fun _ => True) := by
    funext c
    simp [tupleSelector]
  rw [hsel, hsel] at hh
  exact hh

include h in
theorem LocalLift.lowOut {Q : Finset Lattice} (hQ : Q ⊆ P)
    {E : Finset (EdgeOf Lattice)} (hE : B.T'.sites E ⊆ Q)
    {o : Lattice} (ho : o ∈ P) (V : Config G' n) :
    X.lowOut (X.T'.proj o) (Q.image X.T'.proj) (E.image X.T'.projEdge) V =
      B.lowOut o Q E (fun x => V (X.T'.proj x)) := by
  have hh := h.smooth true hQ hE ho V
  have hsel {Y Λ : Type} [AddCommGroup Y] (S : Selections 𝕜 n Y Λ) :
      tupleSelector S true = (fun c => S.tupleOrder c < 6) := by
    funext c
    simp [tupleSelector]
  rw [hsel, hsel] at hh
  exact hh

end SigmaModel.OutputAgreement
