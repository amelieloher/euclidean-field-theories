module

public import SigmaModel.Proofs.Count.RawKept.Cover
public import SigmaModel.Proofs.Count.RawKept.Geometry
public import SigmaModel.Proofs.Count.RawKept.UniformBounds

/-! Comparison of retained joined cover coefficients at L7080–L7092. -/

public section

namespace SigmaModel.CountRawKept

open Bg.Polymer Finset
open scoped Classical

variable {n : ℕ} {G Λ : Type} [AddCommGroup G]
  {T : Periods G} {u : ℝ}

/-- At one output support the joined sum is finite after restricting the label list.
A correction whose graph leaves its support is identically zero. -/
theorem coverPart_finite (S : Selections ℂ n G Λ) (hS : S.IsLocal T u)
    (P : Finset G) (J : Finset (EdgeOf G)) (ls : Finset Λ) (A : ℕ)
    (hls : ∀ C, S.IsMember C → S.support C ⊆ P → C ⊆ ls) :
    let keys := ((P.powerset ×ˢ (P ×ˢ (univ : Finset (Fin 2))).powerset).image Sum.inl) ∪
      ls.powerset.image Sum.inr
    let ds := keys.powerset
    ∀ q, (∑' D : Finset (Selections.CorrKey G ⊕ Finset Λ),
      if D.card ≤ A then S.coverSummand T u P J D q else 0) =
      ∑ D ∈ ds, if D.card ≤ A then S.coverSummand T u P J D q else 0 := by
  classical
  intro keys ds q
  apply tsum_eq_sum
  intro D hD
  by_cases ha : D.card ≤ A
  · rw [ite_eq_left ha]
    by_cases hjoin : S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧
        D.toRight.biUnion S.outsOf = J
    · by_cases hbad : ∃ l ∈ D.toLeft, ¬ T.sites l.2 ⊆ l.1
      · exact coverSummand_zero_outside S T u hS P J D q hbad
      · exfalso
        apply hD
        apply mem_powerset.mpr
        intro l hl
        have hsupp : S.joinSupp l ⊆ P := by
          intro x hx
          rw [← hjoin.2.1]
          exact mem_biUnion.mpr ⟨l, hl, hx⟩
        cases l with
        | inl k =>
          have hleft : k ∈ D.toLeft := by simpa using hl
          have hsub : k.1 ⊆ P := hsupp
          have hgraph : k.2 ⊆ P ×ˢ (univ : Finset (Fin 2)) := by
            intro e he
            have hx : e.1 ∈ T.sites k.2 := mem_union_left _
              (mem_image_of_mem _ he)
            have hs : T.sites k.2 ⊆ k.1 := by
              by_contra hn
              exact hbad ⟨k, hleft, hn⟩
            exact mem_product.mpr ⟨hsub (hs hx), mem_univ _⟩
          exact mem_union_left _ (mem_image.mpr ⟨k,
            mem_product.mpr ⟨mem_powerset.mpr hsub, mem_powerset.mpr hgraph⟩, rfl⟩)
        | inr C =>
          have hright : C ∈ D.toRight := by simpa using hl
          have hC := hjoin.1.2.2.1 C hright
          exact mem_union_right _ (mem_image.mpr ⟨C, mem_powerset.mpr
            (hls C hC hsupp), rfl⟩)
    · simp [Selections.coverSummand, hjoin]
  · rw [ite_eq_right ha]

/-- A bounded retained support and a bounded label list give a uniform coefficient
comparison for the cover, if the fixed member weights and the full smooth terms are close. -/
theorem cover_key_near (Q N A : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (T : Periods G) (u : ℝ) (S : Selections ℂ n G Λ)
      (w : Finset Λ → Config G n → ℂ)
      (_hS : S.IsLocal T u) (_hS' : ({S with weight := w} : Selections ℂ n G Λ).IsLocal T u)
      (P : Finset G) (J : Finset (EdgeOf G)) (ls : Finset Λ)
      (_hP : P.card ≤ Q) (_hls : ls.card ≤ N)
      (_hlabels : ∀ C, S.IsMember C → S.support C ⊆ P → C ⊆ ls)
      (τ : ℝ), 0 ≤ τ →
      (∀ C, S.IsMember C → S.support C ⊆ P → ∀ q,
        ‖S.member T u C q‖ ≤ 1 ∧
        ‖({S with weight := w} : Selections ℂ n G Λ).member T u C q‖ ≤ 1 ∧
        ‖S.member T u C q - ({S with weight := w} : Selections ℂ n G Λ).member
          T u C q‖ ≤ τ) →
      (∀ l : Selections.CorrKey G, l.1 ⊆ P → ∀ o ∈ l.1, ∀ q, T.Short u l.2 q →
        ‖S.smoothOut T u o l.1 l.2 q‖ ≤ 1 ∧
        ‖({S with weight := w} : Selections ℂ n G Λ).smoothOut T u o l.1 l.2 q‖ ≤ 1 ∧
        ‖S.smoothOut T u o l.1 l.2 q - ({S with weight := w} : Selections ℂ n G Λ).smoothOut
          T u o l.1 l.2 q‖ ≤ τ) →
      ∀ q, ‖(∑' D : Finset (Selections.CorrKey G ⊕ Finset Λ),
          if D.card ≤ A then S.coverSummand T u P J D q else 0) -
          (∑' D : Finset (Selections.CorrKey G ⊕ Finset Λ),
          if D.card ≤ A then ({S with weight := w} : Selections ℂ n G Λ).coverSummand
            T u P J D q else 0)‖ ≤ K * τ := by
  classical
  let B := Real.exp Q + 1
  let C := max 1 (Real.exp (2 * (Q : ℝ)) * Real.exp Q * Q)
  let D₀ : ℕ := 2 ^ (2 ^ Q * 2 ^ (Q * 2) + 2 ^ N)
  let K := max 1 ((D₀ : ℝ) * (A : ℝ) * B ^ A * C)
  have hB : 1 ≤ B := by dsimp [B]; linarith [Real.exp_pos (Q : ℝ)]
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨K, le_max_left _ _, ?_⟩
  intro T u S w hS hS' P J ls hP hls hlabels τ hτ hm hc q
  let S' := {S with weight := w}
  let keys : Finset (Selections.CorrKey G ⊕ Finset Λ) :=
    ((P.powerset ×ˢ (P ×ˢ (univ : Finset (Fin 2))).powerset).image Sum.inl) ∪
      ls.powerset.image Sum.inr
  let ds := keys.powerset
  have hl' : ∀ C, S'.IsMember C → S'.support C ⊆ P → C ⊆ ls := hlabels
  rw [coverPart_finite S hS P J ls A hlabels,
    coverPart_finite S' hS' P J ls A hl', ← Finset.sum_sub_distrib]
  have hd (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :
      ‖(if D.card ≤ A then S.coverSummand T u P J D q else 0) -
        (if D.card ≤ A then S'.coverSummand T u P J D q else 0)‖ ≤
        A * B ^ A * (C * τ) := by
    by_cases ha : D.card ≤ A
    · rw [ite_eq_left ha, ite_eq_left ha]
      by_cases hjoin : S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧
          D.toRight.biUnion S.outsOf = J
      · have hf (l : Selections.CorrKey G) (hl : l ∈ D.toLeft) :
            ‖S.corr T u l q‖ ≤ B ∧ ‖S'.corr T u l q‖ ≤ B ∧
              ‖S.corr T u l q - S'.corr T u l q‖ ≤ C * τ := by
          have hsub : l.1 ⊆ P := by
            intro x hx
            rw [← hjoin.2.1]
            exact mem_biUnion.mpr ⟨Sum.inl l, by simpa using hl, hx⟩
          have hcard : (l.1.card : ℝ) ≤ Q := by exact_mod_cast (card_le_card hsub).trans hP
          obtain ⟨h₁, h₂, h₃⟩ := corr_near S T u w l 1 Q τ zero_le_one
            (Nat.cast_nonneg _) hτ hcard (hc l hsub) q
          refine ⟨by simpa [B] using h₁, by simpa [B] using h₂, ?_⟩
          simp only [mul_one] at h₃
          exact h₃.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ)
        have hg (C' : Finset Λ) (hC' : C' ∈ D.toRight) :
            ‖S.member T u C' q‖ ≤ B ∧ ‖S'.member T u C' q‖ ≤ B ∧
              ‖S.member T u C' q - S'.member T u C' q‖ ≤ C * τ := by
          have hsub : S.support C' ⊆ P := by
            intro x hx
            rw [← hjoin.2.1]
            exact mem_biUnion.mpr ⟨Sum.inr C', by simpa using hC', hx⟩
          obtain ⟨h₁, h₂, h₃⟩ := hm C' (hjoin.1.2.2.1 C' hC') hsub q
          exact ⟨h₁.trans hB, h₂.trans hB, h₃.trans (le_mul_of_one_le_left hτ hC)⟩
        have hh := coverSummand_near S T u w P J D q B (C * τ) hB
          (mul_nonneg (zero_le_one.trans hC) hτ) hf hg
        exact hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (by exact_mod_cast ha) (pow_le_pow_right₀ hB ha)
            (by positivity) (Nat.cast_nonneg _)) (by positivity))
      · have hjoin' : ¬ (S'.IsJoined D ∧ supportUnion S'.joinSupp D = P ∧
            D.toRight.biUnion S'.outsOf = J) := hjoin
        simp only [Selections.coverSummand, ite_eq_right hjoin, ite_eq_right hjoin',
          sub_self, norm_zero]
        positivity
    · simp only [ite_eq_right ha, sub_self, norm_zero]
      positivity
  have hkeys : keys.card ≤ 2 ^ Q * 2 ^ (Q * 2) + 2 ^ N := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · apply card_image_le.trans
      simp only [card_product, card_powerset, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hP)
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right 2 hP))
    · apply card_image_le.trans
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) hls
  have hcard : ds.card ≤ D₀ := by
    rw [show ds = keys.powerset from rfl, card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) hkeys
  calc
    _ ≤ ∑ D ∈ ds, ‖(if D.card ≤ A then S.coverSummand T u P J D q else 0) -
          (if D.card ≤ A then S'.coverSummand T u P J D q else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _D ∈ ds, A * B ^ A * (C * τ) := sum_le_sum fun D _ => hd D
    _ = (ds.card : ℝ) * (A * B ^ A * (C * τ)) := by simp [nsmul_eq_mul]
    _ ≤ K * τ := by
      calc
        _ ≤ (D₀ : ℝ) * (A * B ^ A * (C * τ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = ((D₀ : ℝ) * A * B ^ A * C) * τ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ

/-- Every assigned output bond has its lower endpoint in the joined support. -/
theorem coverSummand_support (S : Selections ℂ n G Λ) (hS : S.IsLocal T u)
    (P : Finset G) (J : Finset (EdgeOf G)) (D : Finset (Selections.CorrKey G ⊕ Finset Λ))
    (q : Config G n) (h : ∃ e ∈ J, e.1 ∉ P) :
    S.coverSummand T u P J D q = 0 := by
  classical
  unfold Selections.coverSummand
  split
  · rename_i hj
    obtain ⟨e, he, hnot⟩ := h
    rw [← hj.2.2] at he
    obtain ⟨C, hC, he⟩ := mem_biUnion.mp he
    obtain ⟨l, hl, he⟩ := mem_biUnion.mp he
    have hx : e.1 ∈ S.supp l := by
      have hb := hS.outs_sub l he
      exact (mem_product.mp (mem_filter.mp hb).1).1
    exact (hnot (by
      rw [← hj.2.1]
      exact mem_biUnion.mpr ⟨Sum.inr C, by simpa using hC,
        mem_biUnion.mpr ⟨l, hl, hx⟩⟩)).elim
  · rfl

end SigmaModel.CountRawKept
