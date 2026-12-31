module

public import SigmaModel.Proofs.Obs.Isometry.RootSymbol

/-!
# Root differences in the common weighted coefficient norm (L6816–L6821).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift Complex

theorem edgeSymbol_sub_bound {β β' : EdgeCoef} {a B B' t : ℝ} (ha : 0 < a)
    (hβ : β.DistLe 0 a B) (hβ' : β'.DistLe 0 a B')
    (hd : β.DistLe β' a t) (i j : Fin 2) :
    StripSymbol (a / 2) t (fun p => edgeSymbol β p i j - edgeSymbol β' p i j) := by
  have h := edgeSymbol_strip ha hβ i j
  have h' := edgeSymbol_strip ha hβ' i j
  have hh := strip_sub h h'
  refine ⟨hh.1, hh.2.1, ?_⟩
  intro p hp
  have hd' : FormDistLe (fun z => β z i j - β' z i j) 0 a t := by
    simpa only [FormDistLe, Pi.zero_apply, sub_zero] using entry_dist hd i j
  have he : edgeSymbol β p i j - edgeSymbol β' p i j =
      waveSymbol (fun z => β z i j - β' z i j) p := by
    rw [edgeSymbol, edgeSymbol, Matrix.of_apply, Matrix.of_apply]
    unfold waveSymbol
    simp only [ofReal_sub, sub_mul]
    exact (((waveSymbol_weighted ha (entry_dist hβ i j)).2.1 p hp).of_norm.tsum_sub
      ((waveSymbol_weighted ha (entry_dist hβ' i j)).2.1 p hp).of_norm).symm
  change ‖edgeSymbol β p i j - edgeSymbol β' p i j‖ ≤ t
  rw [he]
  exact (waveSymbol_weighted ha hd').1.2.2 p hp

theorem positiveRoot_difference (a B γ : ℝ) (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ β β' : EdgeCoef,
      β.DistLe 0 a B → β'.DistLe 0 a B →
      (∀ z i j, β (-z) j i = β z i j) →
      (∀ z i j, β' (-z) j i = β' z i j) →
      (∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol β (realMomentum p)) γ) →
      (∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol β' (realMomentum p)) γ) →
      ∀ t, β.DistLe β' a t →
        (positiveRoot β).DistLe (positiveRoot β') b (C * t) := by
  obtain ⟨a', M, ha', ha'a, hM, hroot⟩ :=
    StripSquareRoot.proof (a / 2) B γ (half_pos ha) hB hγ
  obtain ⟨a'', M', ha'', ha''a, hM', hdiff⟩ :=
    StripSquareRootDifference.proof (a / 2) B γ (half_pos ha) hB hγ
  let r := min a' a''
  have hr : 0 < r := lt_min ha' ha''
  let b := r / 2
  have hb : 0 < b := half_pos hr
  have hbr : b < r := by dsimp [b]; linarith
  obtain ⟨K, hK, hk⟩ := coeff_edges_dist r b hb.le hbr
  refine ⟨b, K * M', hb, by positivity, ?_⟩
  intro β β' hβ hβ' hs hs' hpos hpos' t hd
  have ht : 0 ≤ t := by simpa using hd ∅
  have hA : IsPositiveStripTwo (a / 2) B γ (edgeSymbol β) :=
    ⟨edgeSymbol_strip ha hβ, fun p => ⟨edgeSymbol_hermitian hs p, hpos p⟩⟩
  have hA' : IsPositiveStripTwo (a / 2) B γ (edgeSymbol β') :=
    ⟨edgeSymbol_strip ha hβ', fun p => ⟨edgeSymbol_hermitian hs' p, hpos' p⟩⟩
  have h1 i j := strip_mono_bound ((hroot _ hA).2.1 i j).1 (min_le_left a' a'') le_rfl
  have h2 i j := strip_mono_bound ((hroot _ hA').2.1 i j).1 (min_le_left a' a'') le_rfl
  have h3 i j := strip_mono_bound
    (hdiff _ _ hA hA' t ht (fun p hp i j => (edgeSymbol_sub_bound ha hβ hβ' hd i j).2.2 p hp)
      i j)
    (min_le_right a' a'') le_rfl
  simpa only [positiveRoot, mul_assoc] using
    hk M M (M' * t) _ _ (mul_nonneg hM'.le ht) h1 h2 h3

end SigmaModel.ObsIsometry
