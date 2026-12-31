module

public import SigmaModel.Proofs.Count.TransferCover.MaskBudget
public import SigmaModel.Proofs.Count.TransferCover.PointBudget
public import SigmaModel.Proofs.Count.TransferCover.JoinedCoverNorm
public import SigmaModel.Proofs.Count.Distance.WeightedNorm

/-! Uniform transfer at fixed length and uniform row and cover bounds (L7071). -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- The fixed-depth mask and cover transfer with all absolute bounds collected in B. -/
theorem restore_join_transfer (T : Periods G) (M : ℕ) (u B ε : ℝ)
    (hM : 1 ≤ M) (hu : 0 < u) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ t > 0, ∀ (R S : Restoration ℂ n) (F H : TermFamily ℂ n G)
      (K L : WeightFamily ℂ n G),
      R.M = M → S.M = M → R.u = u → S.u = u → R.sym = S.sym →
      RestorationRows R B → RestorationRows S B → RestorationRowDifferences R S t →
      CountRemainder.smoothNorm T 7 M u 32 (F - H) ≤ ENNReal.ofReal t →
      CountRemainder.coverNorm T M 32 (K - L) ≤ ENNReal.ofReal t →
      (∀ P J V, ‖K P J V‖ ≤ B ∧ ‖L P J V‖ ≤ B) →
      (∀ P J V, P = ∅ → K P J V = 0 ∧ L P J V = 0) →
      (∀ P V, ‖R.changeOn T F P V‖ ≤ B ∧ ‖S.changeOn T H P V‖ ≤ B) →
      CountRemainder.coverNorm T M 33 (R.coverOn T F K - S.coverOn T H L) ≤
        ENNReal.ofReal B →
      (∀ P J V, (R.coverOn T F K - S.coverOn T H L) P J V ≠ 0 → T.sites J ⊆ P) →
      CountRemainder.coverNorm T M 32 (R.coverOn T F K - S.coverOn T H L) ≤
        ENNReal.ofReal ε := by
  obtain ⟨N, η, hη, hjoin⟩ := joinCover_coverNorm_transfer (n := n) T M hM 32 B B ε
    (by norm_num) hε (fun P : Restoration.ChangeKey T => P.1) Subtype.val_injective
  let A : ℝ := 2 ^ (3 * (2 * M + 1) ^ 2 : ℕ)
  let C := 1 + N * (2 * A + 1) * (6 + 10 * B)
  have hC : 0 < C := by dsimp [C, A]; positivity
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have hh : 0 ≤ (N : ℝ) * (2 * A + 1) * (6 + 10 * B) := by dsimp [A]; positivity
    linarith
  let t := η / C
  have ht : 0 < t := div_pos hη hC
  have htη : t ≤ η := div_le_self hη.le hC1
  refine ⟨t, ht, ?_⟩
  intro R S F H K L hRM hSM hRu hSu hsym hR hS hD hF hK hKb hK0 hc hcover hs
  apply hjoin K L (fun P => R.changeOn T F P.1) (fun P => S.changeOn T H P.1) hs
    (by simpa only [Restoration.coverOn, show (32 : ℝ) + 1 = 33 by norm_num] using hcover)
  · intro P V hP
    obtain ⟨h1, h2⟩ := hc P.1 V
    refine ⟨h1, h2, ?_⟩
    have hd := hD.changeOn_budget hR hS hB ht.le hsym (hRu.trans hSu.symm)
      (hRM.trans hSM.symm) T F H N (fun Y Q E V hV => by
        have hV' : T.Short u E V := by rwa [hRu] at hV
        exact CountRemainder.value_le_smoothNorm (F - H) hu (by norm_num) ht.le hF Y Q E V hV')
      P.1 hP V
    rw [hRM] at hd
    refine hd.trans ?_
    have hle : N * (2 * A + 1) * (6 + 10 * B) ≤ C := by dsimp [C]; linarith
    calc
      _ = (N * (2 * A + 1) * (6 + 10 * B)) * t := by ring
      _ ≤ C * t := mul_le_mul_of_nonneg_right hle ht.le
      _ = η := by dsimp [t]; field_simp
  · intro Q E V hQ hE
    obtain ⟨h1, h2⟩ := hKb Q E V
    refine ⟨h1, h2, ?_⟩
    by_cases h : Q.Nonempty
    · exact (CountRemainder.value_le_coverNorm (K - L) (by norm_num) ht.le hK Q h E V).trans htη
    · obtain ⟨h₁, h₂⟩ := hK0 Q E V (Finset.not_nonempty_iff_eq_empty.mp h)
      rw [h₁, h₂, sub_self, norm_zero]
      exact hη.le

end SigmaModel.CountTransferCover


