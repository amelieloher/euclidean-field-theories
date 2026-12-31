module

public import SigmaModel.Proofs.Count.RawKept.SmoothLocal
public import SigmaModel.Proofs.Count.RawKept.Norm
public import SigmaModel.Proofs.Count.RawKept.SelectionTransport

/-! Weighted norm bound for kept smooth coefficients, L7073–L7078. -/

public section

namespace SigmaModel.CountRawKept

open scoped Classical ENNReal
open Finset

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- A uniform retained-selection comparison at all anchors implies the weighted smooth-list
comparison. The constant before the tolerance only depends on the finite pattern sizes. -/
theorem smooth_norm_near (M A N : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X Y : StepOn ℂ n G G')
      (_hsame : Y.selections = {X.selections with weight := Y.selections.weight})
      (_hT : X.T' = Y.T') (_hu : X.u' = Y.u') (_hX : SmoothBounds X) (_hY : SmoothBounds Y)
      (_hM₁ : X.M' = M) (_hM₂ : Y.M' = M) (τ : ℝ), 0 ≤ τ →
      (∀ o : G', ∃ ls : Finset (StepLabel G G'),
        ls.card ≤ N ∧ ∀ P, o ∈ P → X.T'.load M P ≤ A →
        (∀ C, X.selections.IsBase C → X.selections.support C ⊆ P → C ⊆ ls) ∧
        (∀ C, X.selections.IsBase C → X.selections.support C ⊆ P →
          ∀ o' ∈ X.selections.support C,
            X.T'.JetLe 7 X.u' o' (X.selections.graph X.T' C)
              (fun q => X.selections.weight C q - Y.selections.weight C q) τ)) →
      CountRemainder.smoothNorm X.T' 7 M X.u' p
        (countRawSmoothTrunc X A - countRawSmoothTrunc Y A) ≤ ENNReal.ofReal (K * τ) := by
  obtain ⟨K₀, hK₀, hnear⟩ := smooth_key_near (n := n) (G := G') (Λ := StepLabel G G') M A N hM
  let R := 3 * (M * A)
  let Q := (2 * R + 1) ^ 2
  let D := 2 ^ Q * 2 ^ (2 * Q)
  let K := (D : ℝ) * Real.exp (p * A) * K₀
  have hK : 0 < K := by positivity
  refine ⟨K, hK, ?_⟩
  intro X Y hsame hT hu hX hY hM₁ hM₂ τ hτ h
  let S' := {X.selections with weight := Y.selections.weight}
  have hY' : SelectionSmoothBounds X.T' X.u' S' :=
    selection_pullback hT hu hsame SelectionSmoothBounds hY
  have hh := smoothNorm_finite (T := X.T') (M := M) (u := X.u') (p := p)
    (ε := K₀ * τ) (A := A) (countRawSmoothTrunc X A - countRawSmoothTrunc Y A) D hp
    (by
      intro o
      obtain ⟨ls, hls, hC⟩ := h o
      let B := (finite_graphBall X.T' o R).toFinset
      let keys := (B.powerset ×ˢ (B ×ˢ (univ : Finset (Fin 2))).powerset).filter
        fun k => o ∈ k.1 ∧ X.T'.load M k.1 ≤ A
      have hB : B.card ≤ Q := finite_graphBall_card X.T' o R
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
        obtain ⟨_, ho, hl⟩ := mem_filter.mp hk
        obtain ⟨hlabel, hdiff⟩ := hC k.1 ho hl
        refine ⟨hl, ?_⟩
        have hj := hnear X.T' X.u' X.selections Y.selections.weight hX hY'
          o k.1 k.2 ls ⟨ho, hl⟩ hls hlabel τ hτ hdiff
        have he : Y.selections.smoothPart Y.T' Y.u' (fun c => c.1 + 1 ≤ A) o k.1 k.2 =
            S'.smoothPart X.T' X.u' (fun c => c.1 + 1 ≤ A) o k.1 k.2 :=
          selection_pullback hT.symm hu.symm hsame.symm
            (fun T u S => S.smoothPart T u (fun c => c.1 + 1 ≤ A) o k.1 k.2 =
              S'.smoothPart X.T' X.u' (fun c => c.1 + 1 ≤ A) o k.1 k.2) rfl
        have hyload : Y.T'.load M k.1 ≤ A := hT ▸ hl
        have hxtr : countRawSmoothTrunc X A o k.1 k.2 =
            X.selections.smoothPart X.T' X.u' (fun c => c.1 + 1 ≤ A) o k.1 k.2 := by
          unfold countRawSmoothTrunc
          simp only [hM₁, hl, ite_true]
        have hytr : countRawSmoothTrunc Y A o k.1 k.2 =
            Y.selections.smoothPart Y.T' Y.u' (fun c => c.1 + 1 ≤ A) o k.1 k.2 := by
          unfold countRawSmoothTrunc
          simp only [hM₂, hyload, ite_true]
        change X.T'.JetLe 7 X.u' o k.2
          (countRawSmoothTrunc X A o k.1 k.2 - countRawSmoothTrunc Y A o k.1 k.2) (K₀ * τ)
        rw [hxtr, hytr, he]
        exact hj
      · intro k hk
        have hzero (Z : StepOn ℂ n G G') (hZ : SmoothBounds Z)
            (hT' : Z.T' = X.T') (hM' : Z.M' = M) :
            countRawSmoothTrunc Z A o k.1 k.2 = 0 := by
          unfold countRawSmoothTrunc
          rw [hM', hT']
          by_cases hl : X.T'.load M k.1 ≤ A
          · simp only [hl, ite_true]
            apply smoothPart_support Z.selections (hT' ▸ hZ.2.1)
            by_contra! hn
            apply hk
            have hpB : k.1 ⊆ B := by
              intro x hx
              simp only [B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              exact (LocSiteSums.graphDist_le_of_load X.T'
                (ObsLoads.load_eligible (T := X.T') hM k.1).1 rfl hn.1 hx).trans
                  (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left M hl))
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hpB,
              mem_powerset.mpr ?_⟩, hn.1, hl⟩
            intro e he
            have hsite : e.1 ∈ X.T'.sites k.2 := by
              unfold Periods.sites
              exact mem_union_left _ (mem_image_of_mem _ he)
            exact mem_product.mpr ⟨hpB (hn.2 hsite), mem_univ _⟩
          · simp only [hl, ite_false, Pi.zero_def]
        simp only [Pi.sub_apply, hzero X hX rfl hM₁, hzero Y hY hT.symm hM₂, sub_zero])
  refine hh.trans_eq ?_
  rw [show K * τ = (D : ℝ) * (Real.exp (p * A) * (K₀ * τ)) by dsimp [K]; ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end SigmaModel.CountRawKept
