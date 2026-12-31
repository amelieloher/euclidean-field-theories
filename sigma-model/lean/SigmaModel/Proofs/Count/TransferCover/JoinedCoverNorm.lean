module

public import SigmaModel.Proofs.Count.TransferCover.JoinLocal
public import SigmaModel.Proofs.Count.TransferCover.CoverTransferNorm
public import SigmaModel.Proofs.Obs.Loads.LoadSize

/-! The absolute norm transfer of the restored cover from the bounded
mask-change and raw cover coefficients (L7028, L7062–L7071). -/

public section

open scoped ENNReal

namespace SigmaModel

/-- With a stronger weighted bound on the joined difference, uniformly
close raw and mask coefficients give a uniformly small weaker weighted
difference of the complete joins. -/
theorem joinCover_coverNorm_transfer {G I : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (M : ℕ) (hM : 1 ≤ M) (p B B' ε : ℝ) (hp : 0 ≤ p) (hε : 0 < ε)
    (supp : I → Finset G) (hi : Function.Injective supp) :
    ∃ N : ℕ, ∃ η > 0, ∀ (K L : WeightFamily ℂ n G) (D D' : I → Config G n → ℂ),
      let F := joinCover K supp D - joinCover L supp D'
      (∀ P J V, F P J V ≠ 0 → T.sites J ⊆ P) →
      CountRemainder.coverNorm T M (p + 1) F ≤ ENNReal.ofReal B →
      (∀ i V, (supp i).card ≤ N →
        ‖D i V‖ ≤ B' ∧ ‖D' i V‖ ≤ B' ∧ ‖D i V - D' i V‖ ≤ η) →
      (∀ Q E V, Q.card ≤ N → E.card ≤ N →
        ‖K Q E V‖ ≤ B' ∧ ‖L Q E V‖ ≤ B' ∧ ‖K Q E V - L Q E V‖ ≤ η) →
      CountRemainder.coverNorm T M p F ≤ ENNReal.ofReal ε := by
  obtain ⟨A, ε', hε', htransfer⟩ := CountRemainder.coverNorm_transfer T M hM p B ε hp hε
  obtain ⟨C, hC, hsize⟩ := LoadSize.proof
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C * (M : ℝ) ^ 2 * A)
  obtain ⟨η, hη, hjoin⟩ := joinCover_uniform_card supp hi N B' ε' hε'
  refine ⟨N, η, hη, ?_⟩
  intro K L D D' F hs hb hD hK
  apply htransfer F hs hb
  intro P J V hP
  by_cases hz : F P J V = 0
  · rw [hz, norm_zero]
    exact hε'.le
  have hPJ := hs P J V hz
  have hcardP : (P.card : ℝ) ≤ C * (M : ℝ) ^ 2 * A := by
    refine ((hsize G T M P hM).2.2.2.1).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hP) (by positivity)
  have h1 : P.card ≤ N := by
    have hh : (P.card : ℝ) ≤ (N : ℝ) := by
      nlinarith [hcardP, mul_nonneg (mul_nonneg hC.le (sq_nonneg (M : ℝ)))
        (Nat.cast_nonneg (α := ℝ) A)]
    exact_mod_cast hh
  have h2 : J.card ≤ N := by
    classical
    have hsub : J ⊆ P ×ˢ (Finset.univ : Finset (Fin 2)) := by
      intro j hj
      exact Finset.mem_product.mpr ⟨hPJ (Finset.mem_union_left _
        (Finset.mem_image_of_mem Prod.fst hj)), Finset.mem_univ _⟩
    have hc : J.card ≤ P.card * 2 := (Finset.card_le_card hsub).trans_eq (by simp)
    have hh : (J.card : ℝ) ≤ (N : ℝ) := by
      have hc' : (J.card : ℝ) ≤ (P.card : ℝ) * 2 := by exact_mod_cast hc
      linarith
    exact_mod_cast hh
  exact hjoin P J h1 h2 K L D D' V
    (fun i hi => hD i V ((Finset.card_le_card hi).trans h1))
    (fun Q hQ E hE => hK Q E V ((Finset.card_le_card hQ).trans h1)
      ((Finset.card_le_card hE).trans h2))

end SigmaModel


