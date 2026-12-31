module

public import SigmaModel.Proofs.Exp.OutputSymmetry.Reindex

/-! Transport of the logarithm under a relabeling of selections, L1680–L1684 and L1752. -/

public section

namespace SigmaModel.OutputSymmetryTools

open Bg.Polymer Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
  {S : Selections 𝕜 n G Λ} {T : Periods G}

/-- The data needed for a symmetry of all valid selections. -/
structure Relabel (S : Selections 𝕜 n G Λ) (T : Periods G)
    (v : G ≃ G) (b : EdgeOf G ≃ EdgeOf G) (e : Λ ≃ Λ) : Prop where
  valid : ∀ C, S.valid (C.map e.toEmbedding) ↔ S.valid C
  supp : ∀ C, S.valid C → ∀ l ∈ C, S.supp (e l) = (S.supp l).map v.toEmbedding
  anchor : ∀ C, S.valid C → ∀ l ∈ C, ∀ o, S.anchor (e l) (v o) = S.anchor l o
  weight : ∀ C, S.valid C → ∀ V,
    S.weight (C.map e.toEmbedding) V = S.weight C (V ∘ v)
  outs : ∀ l, S.outs (e l) = (S.outs l).map b.toEmbedding
  order : ∀ l, S.order (e l) = S.order l
  bonds : ∀ P, T.bondsIn (P.map v.toEmbedding) = (T.bondsIn P).map b.toEmbedding
  diff : ∀ (V : Config G n) f, ‖T.diff V (b f)‖ = ‖T.diff (V ∘ v) f‖

variable {v : G ≃ G} {b : EdgeOf G ≃ EdgeOf G} {e : Λ ≃ Λ}
  (h : Relabel S T v b e)

include h

theorem support_map (C : Finset Λ) (hc : S.valid C) :
    S.support (C.map e.toEmbedding) = (S.support C).map v.toEmbedding :=
  map_biUnion_of e v C (h.supp C hc)

theorem graph_map (C : Finset Λ) (hc : S.valid C) :
    S.graph T (C.map e.toEmbedding) = (S.graph T C).map b.toEmbedding := by
  unfold Selections.graph
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_map_equiv]
  constructor
  · rintro ⟨l, hl, hy⟩
    refine ⟨e.symm l, hl, ?_⟩
    have he := h.supp C hc (e.symm l) hl
    rw [e.apply_symm_apply] at he
    simpa only [he, h.bonds, Finset.mem_map_equiv] using hy
  · rintro ⟨l, hl, hy⟩
    refine ⟨e l, by simpa using hl, ?_⟩
    simpa only [h.supp C hc l hl, h.bonds, Finset.mem_map_equiv] using hy

theorem outs_map (C : Finset Λ) :
    S.outsOf (C.map e.toEmbedding) = (S.outsOf C).map b.toEmbedding := by
  unfold Selections.outsOf
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_map_equiv]
  constructor
  · rintro ⟨l, hl, hy⟩
    refine ⟨e.symm l, hl, ?_⟩
    have he := h.outs (e.symm l)
    rw [e.apply_symm_apply] at he
    simpa only [he, Finset.mem_map_equiv] using hy
  · rintro ⟨l, hl, hy⟩
    refine ⟨e l, by simpa using hl, ?_⟩
    simpa only [h.outs, Finset.mem_map_equiv] using hy

theorem base_map (C : Finset Λ) : S.IsBase (C.map e.toEmbedding) ↔ S.IsBase C := by
  unfold Selections.IsBase
  rw [h.valid, outs_map h]
  by_cases hc : S.valid C
  · rw [connected_map_of e v C (h.supp C hc)]
    simp
  · simp [hc]

theorem member_map (C : Finset Λ) :
    S.IsMember (C.map e.toEmbedding) ↔ S.IsMember C := by
  unfold Selections.IsMember
  rw [h.valid, outs_map h]
  by_cases hc : S.valid C
  · rw [connected_map_of e v C (h.supp C hc)]
    simp
  · simp [hc]

theorem test_map (C : Finset Λ) (hc : S.valid C) (u : ℝ) (V : Config G n) :
    S.test T u V (C.map e.toEmbedding) ↔ S.test T u (V ∘ v) C := by
  unfold Selections.test
  rw [outs_map h, graph_map h C hc]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · intro f hf
      simpa [h.diff] using ha (b f) (by simpa using hf)
    · intro f hf hd
      have := hb (b f) (by simpa using hf) (by simpa [h.diff] using hd)
      simpa using this
  · rintro ⟨ha, hb⟩
    constructor
    · intro f hf
      simpa [← h.diff] using ha (b.symm f) (by simpa using hf)
    · intro f hf hd
      have := hb (b.symm f) (by simpa using hf)
        (by simpa [← h.diff] using hd)
      simpa using this

/-- Change of variables of ordered tuples, retaining the positions. -/
def tupleEquiv (e : Λ ≃ Λ) : Tuple (Finset Λ) ≃ Tuple (Finset Λ) :=
  Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => e.finsetCongr

theorem tupleOrder_map (c : Tuple (Finset Λ)) :
    S.tupleOrder (tupleEquiv e c) = S.tupleOrder c := by
  unfold Selections.tupleOrder
  change (∑ i, ∑ l ∈ (c.2 i).map e.toEmbedding, S.order l) = _
  simp [Finset.sum_map, h.order]

theorem tupleWeight_map (c : Tuple (Finset Λ)) (hc : ∀ i, S.valid (c.2 i))
    (V : Config G n) :
    S.tupleWeight (tupleEquiv e c) V = S.tupleWeight c (V ∘ v) := by
  have hg := tupleGraph_map_of S.support S.support e.finsetCongr v c
    (fun i => support_map h (c.2 i) (hc i))
  unfold Selections.tupleWeight
  change ((factorialWeight c * ursell (tupleGraph S.support
    ⟨c.1, e.finsetCongr ∘ c.2⟩) : ℝ) : 𝕜) *
      (∏ i, S.weight ((c.2 i).map e.toEmbedding) V) = _
  rw [hg]
  congr 1
  exact Finset.prod_congr rfl fun i _ => h.weight _ (hc i) V

theorem smoothSummand_map (sel : Tuple (Finset Λ) → Prop)
    (hs : ∀ c, sel (tupleEquiv e c) ↔ sel c)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) (V : Config G n) :
    S.smoothSummand T sel (v o) (P.map v.toEmbedding) (E.map b.toEmbedding)
      (tupleEquiv e c) V = S.smoothSummand T sel o P E c (V ∘ v) := by
  have hb : (∀ i, S.IsBase ((tupleEquiv e c).2 i)) ↔ ∀ i, S.IsBase (c.2 i) := by
    change (∀ i, S.IsBase ((c.2 i).map e.toEmbedding)) ↔ _
    simp [base_map h]
  by_cases hc : ∀ i, S.IsBase (c.2 i)
  · have hv i := (hc i).2.1
    have hp : S.tupleSupp (tupleEquiv e c) = (S.tupleSupp c).map v.toEmbedding := by
      unfold Selections.tupleSupp tupleSupport
      change (Finset.univ.biUnion fun i => S.support ((c.2 i).map e.toEmbedding)) = _
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map_equiv,
        support_map h _ (hv _)]
    have he : S.tupleGraphOf T (tupleEquiv e c) =
        (S.tupleGraphOf T c).map b.toEmbedding := by
      unfold Selections.tupleGraphOf
      change (Finset.univ.biUnion fun i => S.graph T ((c.2 i).map e.toEmbedding)) = _
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map_equiv,
        graph_map h _ (hv _)]
    have ha : S.tupleAnchor (tupleEquiv e c) (v o) = S.tupleAnchor c o := by
      unfold Selections.tupleAnchor
      change (∑ i, ∑ l ∈ (c.2 i).map e.toEmbedding, S.anchor l (v o)) /
        (∑ i, (((c.2 i).map e.toEmbedding).card : ℝ)) = _
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun l hl => h.anchor _ (hv i) l hl o
      · simp
    simp only [Selections.smoothSummand, hb, hs, hp, he,
      (Finset.map_injective v.toEmbedding).eq_iff,
      (Finset.map_injective b.toEmbedding).eq_iff, ha, tupleWeight_map h c hv V]
  · simp [Selections.smoothSummand, hb, hc]

theorem smoothPart_map (sel : Tuple (Finset Λ) → Prop)
    (hs : ∀ c, sel (tupleEquiv e c) ↔ sel c)
    (u : ℝ) (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) :
    S.smoothPart T u sel (v o) (P.map v.toEmbedding) (E.map b.toEmbedding) V =
      S.smoothPart T u sel o P E (V ∘ v) := by
  have hd : (∀ f ∈ E.map b.toEmbedding, ‖T.diff V f‖ < 4 * u) ↔
      ∀ f ∈ E, ‖T.diff (V ∘ v) f‖ < 4 * u := by
    constructor
    · intro hh f hf
      simpa [h.diff] using hh (b f) (by simpa using hf)
    · intro hh f hf
      simpa [← h.diff] using hh (b.symm f) (by simpa using hf)
  unfold Selections.smoothPart
  by_cases hshort : ∀ f ∈ E, ‖T.diff (V ∘ v) f‖ < 4 * u
  · rw [ite_eq_left (hd.mpr hshort), ite_eq_left hshort]
    congr 1
    rw [← (tupleEquiv e).tsum_eq]
    exact tsum_congr (smoothSummand_map h sel hs o P E · V)
  · rw [ite_eq_right (fun hh => hshort (hd.mp hh)), ite_eq_right hshort]

end SigmaModel.OutputSymmetryTools


