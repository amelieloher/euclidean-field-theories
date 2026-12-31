module

public import SigmaModel.Proofs.Exp.WeightSplit.Mask

/-!
# Tail factors for WeightSplit (L1463–L1467, L1501–L1505)

A distant output mark can change the global clipping flag,
but cannot alter the output mask at any retained tail origin.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

omit [AddCommGroup G] [AddCommGroup G'] in
theorem hasOutput_union_left {C D : Finset (StepLabel G G')}
    (h : hasOutput (StepOn.patternOf C)) : hasOutput (StepOn.patternOf (C ∪ D)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨l, hl, hle⟩ := Finset.mem_biUnion.mp he
  exact ⟨e, Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ hl, hle⟩⟩

theorem tail_union_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hR : 0 < X.S.rStar) (hu : 0 < X.u')
    (hs : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side)
    {C D : Finset (StepLabel G G')} {V : Config G' n}
    (hV : X.selections.test X.T' X.u' V C)
    {o : G'} {P : Finset G'} {r : Fin 3} (hl : StepLabel.term .tail o P r ∈ C)
    (B : Finset G') (q : Config G n) :
    X.tailOut ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ o P =
      X.tailOut ⟨B, StepOn.patternOf C, V, q⟩ o P := by
  unfold StepOn.tailOut
  apply Finset.sum_congr rfl
  intro e _
  by_cases hmark : hasOutput (StepOn.patternOf C)
  · simp only [ite_eq_left hmark, ite_eq_left (hasOutput_union_left (D := D) hmark)]
    rfl
  · by_cases hmark' : hasOutput (StepOn.patternOf (C ∪ D))
    · simp only [ite_eq_right hmark, ite_eq_left hmark']
      by_cases he : coarseEndWeight X.T' e o = 0
      · simp [he]
      · have hbase : e.1 = o ∨ X.T'.tip e = o := by
          by_contra! hn
          exact he (by simp [coarseEndWeight, hn.1, hn.2])
        have hclose : Close X.T (X.g.blockPlace (X.T'.lift o))
            (coarsePos X e) (10 * X.M) := by
          rcases hbase with he | he
          · rw [← he]
            exact (coarse_base (T := X.T) hg e).symm.mono (by
              linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
          · rw [← he]
            exact (coarse_tip (T := X.T) hg hc e).symm.mono (by
              linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
        rw [mask_one_near_place X hg hc hM hR hu hs hV hmark hl
          (by simp [StepOn.place]) hclose]
        rfl
    · simp only [ite_eq_right hmark, ite_eq_right hmark']
      rfl

end SigmaModel.ExpWeightSplit
