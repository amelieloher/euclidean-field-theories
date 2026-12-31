module

public import SigmaModel.Proofs.Count.RawTail.Grouping

/-! Signed raw cover tails for CountRuleRawTail, L7062–L7071. -/

public section

open scoped ENNReal Classical

namespace SigmaModel.CountRawTail

open Bg.Polymer

variable {n : ℕ} {G Λ : Type} [AddCommGroup G]

private theorem cover_difference (S : Selections ℂ n G Λ) (T : Periods G)
    (u : ℝ) (M A : ℕ) (P : Finset G) (J : Finset (EdgeOf G)) (q : Config G n)
    (hs : Summable fun D => ‖S.coverSummand T u P J D q‖) :
    S.coverOut T u P J q -
      (if T.load M P ≤ A then
        ∑' D, if D.card ≤ A then S.coverSummand T u P J D q else 0 else 0) =
      ∑' D, if A < T.load M P ∨ A < D.card then S.coverSummand T u P J D q else 0 := by
  unfold Selections.coverOut
  by_cases hP : T.load M P ≤ A
  · simp only [hP, ite_true, not_lt_of_ge hP, false_or]
    have hret : Summable fun D => if D.card ≤ A then S.coverSummand T u P J D q else 0 := by
      apply Summable.of_norm
      apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro D
      split_ifs <;> simp
    rw [← hs.of_norm.tsum_sub hret]
    apply tsum_congr
    intro D
    by_cases hD : D.card ≤ A
    · simp [hD, not_lt_of_ge hD]
    · simp [hD, Nat.lt_of_not_ge hD]
  · simp [hP, Nat.lt_of_not_ge hP]

/-- The cover tail has a uniform weighted site norm in either order of subtraction. -/
theorem cover_tail {S : Selections ℂ n G Λ} {T : Periods G} {M : ℕ} {u p : ℝ}
    (hp : 0 ≤ p)
    (N : Finset (Selections.CorrKey G ⊕ Finset Λ) → ℝ)
    (hN : ∀ D, 0 ≤ N D)
    (hval : ∀ P J D q, ‖S.coverSummand T u P J D q‖ ≤ N D)
    (hbound : SiteLe T M (p + 1) (supportUnion S.joinSupp) (fun D => 2 ^ D.card * N D) 1)
    (hs : ∀ P J q, Summable fun D => ‖S.coverSummand T u P J D q‖) (A : ℕ) :
    let F := S.coverOut T u
    let F' : WeightFamily ℂ n G := fun P J q => if T.load M P ≤ A then
      ∑' D, if D.card ≤ A then S.coverSummand T u P J D q else 0 else 0
    CountRemainder.coverNorm T M p (F - F') ≤ ENNReal.ofReal (1 / ((A : ℝ) + 1)) ∧
    CountRemainder.coverNorm T M p (F' - F) ≤ ENNReal.ofReal (1 / ((A : ℝ) + 1)) := by
  intro F F'
  constructor
  all_goals
    unfold CountRemainder.coverNorm
    apply iSup_le
    intro x
    let key (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :=
      (supportUnion S.joinSupp D, D.toRight.biUnion S.outsOf)
    let load (k : Finset G × Finset (EdgeOf G)) := T.load M k.1
    let W (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :=
      if x ∈ (key D).1 then N D else 0
    have hw (D) : 0 ≤ W D := by
      dsimp [W]; split_ifs <;> simp_all
    have hsum : Summable W := by
      apply summable_of_sum_le hw
      intro Y
      let Y' := Y.filter fun D => x ∈ (key D).1
      have he : ∑ D ∈ Y, W D = ∑ D ∈ Y', N D := by
        simp [W, Y', Finset.sum_filter]
      rw [he]
      refine (Finset.sum_le_sum fun D _ => ?_).trans (hbound x Y' fun D hD =>
        (Finset.mem_filter.mp hD).2)
      calc N D ≤ 2 ^ D.card * N D :=
            le_mul_of_one_le_left (hN D) (one_le_pow₀ (by norm_num))
        _ ≤ Real.exp ((p + 1) * T.load M (supportUnion S.joinSupp D)) *
            (2 ^ D.card * N D) := le_mul_of_one_le_left
              (mul_nonneg (by positivity) (hN D)) (Real.one_le_exp (by positivity))
    let b := discardedMass key load Finset.card W A
    have hbnd := discardedMass_bound key load Finset.card W (fun k => x ∈ k.1)
      p 1 A hw (fun Y hY => by
        have h := hbound x Y hY
        simp only [SiteLe] at hbound
        convert h using 1
        apply Finset.sum_congr rfl
        intro D hD
        simp [load, key, W, hY D hD, mul_assoc]) (fun k => by
        apply hsum.of_nonneg_of_le
        · intro D; unfold discardedMass; split_ifs <;> simp_all
        · intro D; unfold discardedMass; split_ifs <;> simp_all)
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans hbnd
    by_cases hk : x ∈ k.1
    · rw [ite_eq_left hk, ite_eq_left hk]
      apply mul_le_mul' le_rfl
      apply iSup_le
      intro q
      have he := cover_difference S T u M A k.1 k.2 q (hs k.1 k.2 q)
      let f (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :=
        if A < T.load M k.1 ∨ A < D.card then S.coverSummand T u k.1 k.2 D q else 0
      have hnon (D) : 0 ≤ b k D := by
        dsimp [b, discardedMass]; split_ifs <;> simp_all
      have hle (D) : b k D ≤ W D := by
        dsimp [b, discardedMass]; split_ifs <;> simp_all
      have hdom (D) : ‖f D‖ ≤ b k D := by
        by_cases h : key D = k ∧ (A < load k ∨ A < D.card)
        · simp only [f, show A < T.load M k.1 ∨ A < D.card from h.2, ite_true,
            b, discardedMass, h, W, true_and, hk]
          exact hval _ _ _ _
        · have hz : f D = 0 := by
            unfold f Selections.coverSummand
            split_ifs with h₁ h₂
            · exact (h ⟨Prod.ext h₂.2.1 h₂.2.2, h₁⟩).elim
            · rfl
            · rfl
          rw [hz, norm_zero]
          exact hnon D
      have hsm := hsum.of_nonneg_of_le hnon hle
      have hfs := hsm.of_nonneg_of_le (fun D => norm_nonneg (f D)) hdom
      have hnorm : ‖∑' D, f D‖ ≤ ∑' D, b k D :=
        (norm_tsum_le_tsum_norm hfs).trans (hfs.tsum_le_tsum hdom hsm)
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      first
      | change ‖F _ _ q - F' _ _ q‖ ≤ _
        rw [he]
        exact hnorm
      | change ‖F' _ _ q - F _ _ q‖ ≤ _
        rw [norm_sub_rev]
        change ‖F _ _ q - F' _ _ q‖ ≤ _
        rw [he]
        exact hnorm
    · simp [hk]

end SigmaModel.CountRawTail
