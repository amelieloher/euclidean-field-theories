module

public import SigmaModel.Proofs.Count.RawKept.CoverLocal
public import SigmaModel.Proofs.Count.RawKept.Norm
public import SigmaModel.Proofs.Count.RawKept.SelectionTransport

/-! Weighted norm of retained signed cover coefficients (L7080–L7092). -/

public section

namespace SigmaModel.CountRawKept

open scoped ENNReal Classical
open Finset

section

variable {n : ℕ} {G Λ : Type} [AddCommGroup G]

private noncomputable def selectionCoverTrunc (T : Periods G) (u : ℝ) (M A : ℕ)
    (S : Selections ℂ n G Λ) : WeightFamily ℂ n G :=
  fun P J q => if T.load M P ≤ A then
    ∑' D : Finset (Selections.CorrKey G ⊕ Finset Λ),
      if D.card ≤ A then S.coverSummand T u P J D q else 0
  else 0

private theorem coverTrunc_zero (T : Periods G) (u : ℝ) (S : Selections ℂ n G Λ)
    (hS : S.IsLocal T u) (M A : ℕ) (P : Finset G) (J : Finset (EdgeOf G))
    (h : T.load M P > A ∨ ∃ e ∈ J, e.1 ∉ P) :
    selectionCoverTrunc T u M A S P J = 0 := by
  classical
  funext q
  unfold selectionCoverTrunc
  by_cases hl : T.load M P ≤ A
  · rw [ite_eq_left hl]
    have he := h.resolve_left (not_lt_of_ge hl)
    have hz (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :
        S.coverSummand T u P J D q = 0 :=
      coverSummand_support S hS P J D q he
    simp [hz]
  · rw [ite_eq_right hl]
    rfl

private theorem cover_norm_near_selections (M A N : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : Periods G) (u : ℝ) (S : Selections ℂ n G Λ)
      (w : Finset Λ → Config G n → ℂ),
      let S' := {S with weight := w}
      S.IsLocal T u → S'.IsLocal T u →
      (∀ C, S.IsMember C → ∀ q, ‖S.member T u C q‖ ≤ 1) →
      (∀ C, S'.IsMember C → ∀ q, ‖S'.member T u C q‖ ≤ 1) →
      ∀ τ : ℝ, 0 ≤ τ →
      (∀ o : G, ∃ ls : Finset Λ, ls.card ≤ N ∧ ∀ P, o ∈ P → T.load M P ≤ A →
        (∀ C, S.IsMember C → S.support C ⊆ P → C ⊆ ls) ∧
        (∀ C, S.IsMember C → S.support C ⊆ P →
          ∀ q, ‖S.weight C q - w C q‖ ≤ τ)) →
      (∀ o P E q, T.Short u E q →
        ‖S.smoothOut T u o P E q‖ ≤ 1 ∧ ‖S'.smoothOut T u o P E q‖ ≤ 1 ∧
        ‖S.smoothOut T u o P E q - S'.smoothOut T u o P E q‖ ≤ τ) →
      CountRemainder.coverNorm T M p
        (selectionCoverTrunc T u M A S - selectionCoverTrunc T u M A S') ≤
          ENNReal.ofReal (K * τ) := by
  let R := 3 * (M * A)
  let Q := (2 * R + 1) ^ 2
  let D := 2 ^ Q * 2 ^ (2 * Q)
  obtain ⟨K₀, hK₀, hnear⟩ := cover_key_near (n := n) (G := G) (Λ := Λ) Q N A
  let K := (D : ℝ) * Real.exp (p * A) * K₀
  have hK : 0 < K := by positivity
  refine ⟨K, hK, ?_⟩
  intro T u S w S' hX hY hXb hYb τ hτ h hfull
  have hh := coverNorm_finite (T := T) (M := M) (p := p)
    (ε := K₀ * τ) (A := A) (selectionCoverTrunc T u M A S - selectionCoverTrunc T u M A S') D hp
    (by
      intro o
      obtain ⟨ls, hls, hC⟩ := h o
      let B := (finite_graphBall T o R).toFinset
      let keys := (B.powerset ×ˢ (B ×ˢ (univ : Finset (Fin 2))).powerset).filter
        fun k => o ∈ k.1 ∧ T.load M k.1 ≤ A
      have hB : B.card ≤ Q := finite_graphBall_card T o R
      refine ⟨keys, ?_, ?_, ?_⟩
      · calc
          _ ≤ (B.powerset ×ˢ (B ×ˢ (univ : Finset (Fin 2))).powerset).card :=
            card_filter_le _ _
          _ ≤ D := by
            simp only [card_product, card_powerset, card_univ, Fintype.card_fin, D]
            rw [Nat.mul_comm B.card 2]
            exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hB)
              (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 hB))
      · intro k hk
        obtain ⟨hk', ho, hl⟩ := mem_filter.mp hk
        have hpB := mem_powerset.mp (mem_product.mp hk').1
        have hpc : k.1.card ≤ Q := (card_le_card hpB).trans hB
        obtain ⟨hlabel, hdiff⟩ := hC k.1 ho hl
        refine ⟨hl, fun q => ?_⟩
        have hh := hnear T u S w
          hX hY k.1 k.2 ls hpc hls hlabel τ hτ
        have hm (C : Finset (Λ)) (hmember : S.IsMember C)
            (hsub : S.support C ⊆ k.1) (q : Config G n) :
            ‖S.member T u C q‖ ≤ 1 ∧
              ‖S'.member T u C q‖ ≤ 1 ∧
              ‖S.member T u C q - S'.member T u C q‖ ≤ τ := by
          exact ⟨hXb C hmember q, hYb C hmember q,
            member_difference S T u w C q τ hτ (hdiff C hmember hsub q)⟩
        have hc (l : Selections.CorrKey G) (_ : l.1 ⊆ k.1) (o : G) (_ : o ∈ l.1)
            (q : Config G n) (hq : T.Short u l.2 q) :
            ‖S.smoothOut T u o l.1 l.2 q‖ ≤ 1 ∧
              ‖S'.smoothOut T u o l.1 l.2 q‖ ≤ 1 ∧
              ‖S.smoothOut T u o l.1 l.2 q -
                S'.smoothOut T u o l.1 l.2 q‖ ≤ τ := by
          exact hfull o l.1 l.2 q hq
        simp only [selectionCoverTrunc, Pi.sub_apply, hl, ite_true]
        exact hh hm hc q
      · intro k hk ho
        have hz : T.load M k.1 > A ∨ ∃ e ∈ k.2, e.1 ∉ k.1 := by
          by_cases hl : T.load M k.1 ≤ A
          · refine Or.inr ?_
            by_contra! h
            apply hk
            have hpB : k.1 ⊆ B := by
              intro x hx
              simp only [B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              exact (LocSiteSums.graphDist_le_of_load T
                (ObsLoads.load_eligible (T := T) hM k.1).1 rfl ho hx).trans
                  (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left M hl))
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hpB,
              mem_powerset.mpr ?_⟩, ho, hl⟩
            intro e he
            exact mem_product.mpr ⟨hpB (h e he), mem_univ _⟩
          · exact Or.inl (lt_of_not_ge hl)
        simp only [Pi.sub_apply, coverTrunc_zero T u S hX M A _ _ hz,
          coverTrunc_zero T u S' hY M A _ _ hz, sub_zero])
  refine hh.trans_eq ?_
  rw [show K * τ = (D : ℝ) * (Real.exp (p * A) * (K₀ * τ)) by dsimp [K]; ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]


end

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Uniform comparison of cover coefficients at all anchors implies the weighted-list
comparison. The full background coefficients enter through their common short-graph bound. -/
theorem cover_norm_near (M A N : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X Y : StepOn ℂ n G G')
      (_hsame : Y.selections = {X.selections with weight := Y.selections.weight})
      (_hT : X.T' = Y.T') (_hu : X.u' = Y.u')
      (_hX : MemberBounds X) (_hY : MemberBounds Y)
      (_hM₁ : X.M' = M) (_hM₂ : Y.M' = M) (τ : ℝ), 0 ≤ τ →
      (∀ o : G', ∃ ls : Finset (StepLabel G G'),
        ls.card ≤ N ∧ ∀ P, o ∈ P → X.T'.load M P ≤ A →
        (∀ C, X.selections.IsMember C → X.selections.support C ⊆ P → C ⊆ ls) ∧
        (∀ C, X.selections.IsMember C → X.selections.support C ⊆ P →
          ∀ q, ‖X.selections.weight C q - Y.selections.weight C q‖ ≤ τ)) →
      (∀ o P E q, X.T'.Short X.u' E q →
        ‖X.smoothOut o P E q‖ ≤ 1 ∧ ‖Y.smoothOut o P E q‖ ≤ 1 ∧
        ‖X.smoothOut o P E q - Y.smoothOut o P E q‖ ≤ τ) →
      CountRemainder.coverNorm X.T' M p
        (countRawCoverTrunc X A - countRawCoverTrunc Y A) ≤ ENNReal.ofReal (K * τ) := by
  obtain ⟨K, hK, hn⟩ := cover_norm_near_selections
    (n := n) (G := G') (Λ := StepLabel G G') M A N hM p hp
  refine ⟨K, hK, ?_⟩
  intro X Y hs hT hu hX hY hM₁ hM₂ τ hτ h hfull
  let S' := {X.selections with weight := Y.selections.weight}
  have hY' : S'.IsLocal X.T' X.u' :=
    selection_pullback hT hu hs (fun T u S => S.IsLocal T u) hY.2.1
  have hYb : ∀ C, S'.IsMember C → ∀ q, ‖S'.member X.T' X.u' C q‖ ≤ 1 :=
    selection_pullback hT hu hs
      (fun T u S => ∀ C, S.IsMember C → ∀ q, ‖S.member T u C q‖ ≤ 1) hY.2.2
  have hYout : Y.smoothOut = S'.smoothOut X.T' X.u' :=
    selection_pullback hT.symm hu.symm hs.symm
      (fun T u S => S.smoothOut T u = S'.smoothOut X.T' X.u') rfl
  rw [hYout] at hfull
  have hb := hn X.T' X.u' X.selections Y.selections.weight hX.2.1 hY'
    hX.2.2 hYb τ hτ h hfull
  have hx : countRawCoverTrunc X A = selectionCoverTrunc X.T' X.u' M A X.selections := by
    change selectionCoverTrunc X.T' X.u' X.M' A X.selections = _
    rw [hM₁]
  have hy : countRawCoverTrunc Y A = selectionCoverTrunc X.T' X.u' M A S' := by
    change selectionCoverTrunc Y.T' Y.u' Y.M' A Y.selections = _
    rw [hM₂]
    exact selection_pullback hT.symm hu.symm hs.symm
      (fun T u S => selectionCoverTrunc T u M A S = selectionCoverTrunc X.T' X.u' M A S') rfl
  rw [hx, hy]
  exact hb

end SigmaModel.CountRawKept
