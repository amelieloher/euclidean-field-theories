module

public import SigmaModel.Proofs.Exp.OutputSymmetry.Transport

/-! Symmetries of the joined cover at L1714–L1719 and L1752. -/

public section

namespace SigmaModel.OutputSymmetryTools

open Bg.Polymer Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
  {S : Selections 𝕜 n G Λ} {T : Periods G}
  {v : G ≃ G} {b : EdgeOf G ≃ EdgeOf G} {e : Λ ≃ Λ}
  (h : Relabel S T v b e)

private def keyEquiv (v : G ≃ G) (b : EdgeOf G ≃ EdgeOf G) :
    Selections.CorrKey G ≃ Selections.CorrKey G :=
  v.finsetCongr.prodCongr b.finsetCongr

private def joinEquiv (v : G ≃ G) (b : EdgeOf G ≃ EdgeOf G) (e : Λ ≃ Λ) :
    (Selections.CorrKey G ⊕ Finset Λ) ≃ (Selections.CorrKey G ⊕ Finset Λ) :=
  (keyEquiv v b).sumCongr e.finsetCongr

include h

private theorem corr_map (u : ℝ) (k : Selections.CorrKey G) (V : Config G n) :
    S.corr T u (keyEquiv v b k) V = S.corr T u k (V ∘ v) := by
  obtain ⟨P, E⟩ := k
  have ht : T.Short u (E.map b.toEmbedding) V ↔ T.Short u E (V ∘ v) := by
    unfold Periods.Short
    constructor
    · intro hh f hf
      simpa [h.diff] using hh (b f) (by simpa using hf)
    · intro hh f hf
      simpa [← h.diff] using hh (b.symm f) (by simpa using hf)
  unfold Selections.corr
  change NormedSpace.exp (if T.Short u (E.map b.toEmbedding) V then
    ∑ o ∈ P.map v.toEmbedding, S.smoothOut T u o (P.map v.toEmbedding)
      (E.map b.toEmbedding) V else 0) - 1 = _
  rw [ht, Finset.sum_map]
  unfold Selections.smoothOut
  have hh : (∑ o ∈ P, S.smoothPart T u (fun _ => True) (v.toEmbedding o)
      (P.map v.toEmbedding) (E.map b.toEmbedding) V) =
      ∑ o ∈ P, S.smoothPart T u (fun _ => True) o P E (V ∘ v) := by
    exact Finset.sum_congr rfl fun o _ =>
      smoothPart_map h (fun _ => True) (fun _ => Iff.rfl) u o P E V
  rw [hh]

private theorem member_value_map (u : ℝ) (C : Finset Λ) (hc : S.valid C)
    (V : Config G n) :
    S.member T u (C.map e.toEmbedding) V = S.member T u C (V ∘ v) := by
  unfold Selections.member
  rw [test_map h C hc, h.weight C hc]

private theorem joinSupp_map (x : Selections.CorrKey G ⊕ Finset Λ)
    (hc : ∀ C, x = Sum.inr C → S.valid C) :
    S.joinSupp (joinEquiv v b e x) = (S.joinSupp x).map v.toEmbedding := by
  cases x with
  | inl k => rfl
  | inr C => exact support_map h C (hc C rfl)

private theorem allMember_map (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :
    (∀ C ∈ (D.map (joinEquiv v b e).toEmbedding).toRight, S.IsMember C) ↔
      ∀ C ∈ D.toRight, S.IsMember C := by
  rw [joinEquiv, map_toRight_sum]
  constructor
  · intro hh C hc
    exact (member_map h C).mp (hh (e.finsetCongr C)
      (Finset.mem_map.mpr ⟨C, hc, rfl⟩))
  · intro hh C hc
    obtain ⟨C₀, hc₀, rfl⟩ := Finset.mem_map.mp hc
    exact (member_map h C₀).mpr (hh C₀ hc₀)

private theorem joined_map (D : Finset (Selections.CorrKey G ⊕ Finset Λ))
    (hd : ∀ C ∈ D.toRight, S.IsMember C) :
    S.IsJoined (D.map (joinEquiv v b e).toEmbedding) ↔ S.IsJoined D := by
  have hv C (hc : C ∈ D.toRight) : S.valid C := (hd C hc).2.1
  have hs x (hx : x ∈ D) :
      S.joinSupp (joinEquiv v b e x) = (S.joinSupp x).map v.toEmbedding :=
    joinSupp_map h x (fun C he => hv C (by simpa [← he] using hx))
  unfold Selections.IsJoined
  rw [connected_map_of (joinEquiv v b e) v D hs, allMember_map h D]
  rw [joinEquiv, map_toRight_sum, map_toLeft_sum]
  rw [pairwiseDisjoint_map_of e.finsetCongr v D.toRight (fun C hc =>
    support_map h C (hv C hc))]
  have hmeet :
      (∀ l ∈ D.toLeft.map (keyEquiv v b).toEmbedding,
        ∃ C ∈ D.toRight.map e.finsetCongr.toEmbedding, ¬ Disjoint l.1 (S.support C)) ↔
      ∀ l ∈ D.toLeft, ∃ C ∈ D.toRight, ¬ Disjoint l.1 (S.support C) := by
    constructor
    · intro hh l hl
      obtain ⟨C, hc, hC⟩ := hh (keyEquiv v b l) (by simpa using hl)
      obtain ⟨C₀, hc₀, rfl⟩ := Finset.mem_map.mp hc
      refine ⟨C₀, hc₀, ?_⟩
      change ¬ Disjoint (l.1.map v.toEmbedding)
        (S.support (C₀.map e.toEmbedding)) at hC
      simpa [support_map h C₀ (hv C₀ hc₀), Finset.disjoint_map] using hC
    · intro hh l hl
      obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_map.mp hl
      obtain ⟨C, hc, hC⟩ := hh l₀ hl₀
      refine ⟨e.finsetCongr C, Finset.mem_map.mpr ⟨C, hc, rfl⟩, ?_⟩
      change ¬ Disjoint (l₀.1.map v.toEmbedding) (S.support (C.map e.toEmbedding))
      simpa [support_map h C (hv C hc), Finset.disjoint_map] using hC
  rw [hmeet]

private theorem coverSummand_map (u : ℝ) (P : Finset G) (J : Finset (EdgeOf G))
    (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) (V : Config G n) :
    S.coverSummand T u (P.map v.toEmbedding) (J.map b.toEmbedding)
      (D.map (joinEquiv v b e).toEmbedding) V =
      S.coverSummand T u P J D (V ∘ v) := by
  by_cases hd : ∀ C ∈ D.toRight, S.IsMember C
  · have hv C (hc : C ∈ D.toRight) : S.valid C := (hd C hc).2.1
    have hs x (hx : x ∈ D) :
        S.joinSupp (joinEquiv v b e x) = (S.joinSupp x).map v.toEmbedding :=
      joinSupp_map h x (fun C he => hv C (by simpa [← he] using hx))
    have hp : supportUnion S.joinSupp (D.map (joinEquiv v b e).toEmbedding) =
        (supportUnion S.joinSupp D).map v.toEmbedding :=
      map_biUnion_of (joinEquiv v b e) v D hs
    have hj : (D.map (joinEquiv v b e).toEmbedding).toRight.biUnion S.outsOf =
        (D.toRight.biUnion S.outsOf).map b.toEmbedding := by
      rw [joinEquiv, map_toRight_sum]
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_map_equiv]
      constructor
      · rintro ⟨C, hc, hy⟩
        refine ⟨e.finsetCongr.symm C, hc, ?_⟩
        have he := outs_map h (e.finsetCongr.symm C)
        change S.outsOf (e.finsetCongr (e.finsetCongr.symm C)) = _ at he
        rw [Equiv.apply_symm_apply] at he
        simpa only [he, Finset.mem_map_equiv] using hy
      · rintro ⟨C, hc, hy⟩
        refine ⟨e.finsetCongr C, ?_, ?_⟩
        · rw [Equiv.symm_apply_apply]
          exact hc
        · change y ∈ S.outsOf (C.map e.toEmbedding)
          simpa only [outs_map h C, Finset.mem_map_equiv] using hy
    have ht : (S.IsJoined (D.map (joinEquiv v b e).toEmbedding) ∧
        supportUnion S.joinSupp (D.map (joinEquiv v b e).toEmbedding) =
          P.map v.toEmbedding ∧
        (D.map (joinEquiv v b e).toEmbedding).toRight.biUnion S.outsOf =
          J.map b.toEmbedding) ↔
        S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧ D.toRight.biUnion S.outsOf = J := by
      rw [joined_map h D hd, hp, hj]
      simp only [(Finset.map_injective v.toEmbedding).eq_iff,
        (Finset.map_injective b.toEmbedding).eq_iff]
    unfold Selections.coverSummand
    by_cases hh : S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧
        D.toRight.biUnion S.outsOf = J
    · rw [ite_eq_left (ht.mpr hh), ite_eq_left hh, Finset.prod_map]
      apply Finset.prod_congr rfl
      intro x hx
      cases x with
      | inl k => exact corr_map h u k V
      | inr C => exact member_value_map h u C (hv C (by simpa using hx)) V
    · rw [ite_eq_right (fun hf => hh (ht.mp hf)), ite_eq_right hh]
  · have hh : ¬ S.IsJoined D := fun hj => hd hj.2.2.1
    have hh' : ¬ S.IsJoined (D.map (joinEquiv v b e).toEmbedding) :=
      fun hj => hd ((allMember_map h D).mp hj.2.2.1)
    simp [Selections.coverSummand, hh, hh']

theorem coverOut_map (u : ℝ) (P : Finset G) (J : Finset (EdgeOf G)) (V : Config G n) :
    S.coverOut T u (P.map v.toEmbedding) (J.map b.toEmbedding) V =
      S.coverOut T u P J (V ∘ v) := by
  unfold Selections.coverOut
  rw [← (joinEquiv v b e).finsetCongr.tsum_eq]
  exact tsum_congr (coverSummand_map h u P J · V)

end SigmaModel.OutputSymmetryTools

