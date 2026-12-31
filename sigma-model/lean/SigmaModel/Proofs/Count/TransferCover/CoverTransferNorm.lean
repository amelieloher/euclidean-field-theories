module

public import SigmaModel.Proofs.Count.TransferCover.SmallCoverNorm
public import SigmaModel.Proofs.Count.TransferCover.WeightedTail

/-! The weighted norm limit from finite-load coefficient estimates (L7062–L7071). -/

public section

open scoped ENNReal

namespace SigmaModel

/-- A stronger weighted cover bound and uniformly small retained coefficients
give a small weighted cover norm at a weaker exponent. The cutoff and tolerance
are chosen before the family. -/
theorem CountRemainder.coverNorm_transfer {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (M : ℕ) (hM : 1 ≤ M) (p B ε : ℝ)
    (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ A : ℕ, ∃ η > 0, ∀ K : WeightFamily ℂ n G,
      (∀ P J q, K P J q ≠ 0 → T.sites J ⊆ P) →
      CountRemainder.coverNorm T M (p + 1) K ≤ ENNReal.ofReal B →
      (∀ P J q, T.load M P ≤ A → ‖K P J q‖ ≤ η) →
      CountRemainder.coverNorm T M p K ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * B / ε)
  let C := (2 : ℝ) ^ (3 * (2 * (3 * (M * A)) + 1) ^ 2) * Real.exp (p * A)
  have hC : 0 < C := by unfold C; positivity
  let η := ε / (2 * C)
  have hη : 0 < η := div_pos hε (by positivity)
  refine ⟨A, η, hη, ?_⟩
  intro K hs hb hv
  let F : WeightFamily ℂ n G := fun P J q => if T.load M P ≤ A then K P J q else 0
  let H : WeightFamily ℂ n G := fun P J q => if A < T.load M P then K P J q else 0
  have hF : CountRemainder.coverNorm T M p F ≤ ENNReal.ofReal (ε / 2) := by
    have hh := coverNorm_small_le T M A p η hM hp hη.le K hs hv
    change CountRemainder.coverNorm T M p F ≤ ENNReal.ofReal (C * η) at hh
    have he : C * η = ε / 2 := by dsimp [η]; field_simp
    rwa [he] at hh
  have hH : CountRemainder.coverNorm T M p H ≤ ENNReal.ofReal (ε / 2) := by
    refine (coverNorm_tail_le T K (by linarith : p ≤ p + 1) A).trans ?_
    refine (mul_le_mul' le_rfl hb).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [show p - (p + 1) = -1 by ring, neg_one_mul, Real.exp_neg]
    have ha : 2 * B < ε * Real.exp (A : ℝ) := by
      have hh := (div_lt_iff₀ hε).mp hA
      have he := Real.add_one_le_exp (A : ℝ)
      nlinarith [mul_le_mul_of_nonneg_left he hε.le]
    rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  unfold CountRemainder.coverNorm
  apply iSup_le
  intro x
  have he : (∑' k : Finset G × Finset (EdgeOf G), if x ∈ k.1 then
      ENNReal.ofReal (Real.exp (p * T.load M k.1)) * (⨆ q, ‖K k.1 k.2 q‖ₑ) else 0) =
      (∑' k : Finset G × Finset (EdgeOf G), if x ∈ k.1 then
        ENNReal.ofReal (Real.exp (p * T.load M k.1)) * (⨆ q, ‖F k.1 k.2 q‖ₑ) else 0) +
      (∑' k : Finset G × Finset (EdgeOf G), if x ∈ k.1 then
        ENNReal.ofReal (Real.exp (p * T.load M k.1)) * (⨆ q, ‖H k.1 k.2 q‖ₑ) else 0) := by
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro k
    by_cases hx : x ∈ k.1
    · by_cases hk : T.load M k.1 ≤ A
      · simp [hx, hk, F, H, not_lt_of_ge hk]
      · simp [hx, hk, F, H, Nat.lt_of_not_ge hk]
    · simp [hx]
  rw [he]
  have hFx := (le_iSup (fun x : G => ∑' k : Finset G × Finset (EdgeOf G),
    if x ∈ k.1 then ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
      (⨆ q, ‖F k.1 k.2 q‖ₑ) else 0) x).trans hF
  have hHx := (le_iSup (fun x : G => ∑' k : Finset G × Finset (EdgeOf G),
    if x ∈ k.1 then ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
      (⨆ q, ‖H k.1 k.2 q‖ₑ) else 0) x).trans hH
  have hh : 0 ≤ ε / 2 := by positivity
  exact (add_le_add hFx hHx).trans_eq (by rw [← ENNReal.ofReal_add hh hh, add_halves])

end SigmaModel
