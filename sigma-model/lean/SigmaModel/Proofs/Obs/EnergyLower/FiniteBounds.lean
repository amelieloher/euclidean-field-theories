module

public import SigmaModel.Proofs.Exp.Energy.KernelAction

/-! Finite kernel actions with local bounds on their support (L1264–L1265). -/

public section

namespace SigmaModel.ObsEnergyLower

open EnergyLowerAt

/-- An absolute row bound controls the action using only values at its nonzero entries. -/
theorem supported_action_bound {I J : Type} [Fintype J] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : I → J → ℝ} {v : J → V}
    {r b : ℝ} (hK : RowAbs K r) (hb : 0 ≤ b)
    (i : I) (hv : ∀ j, K i j ≠ 0 → ‖v j‖ ≤ b) :
    ‖∑ j, K i j • v j‖ ≤ r * b := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, ‖K i j‖ * b := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      by_cases hj : K i j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left (hv j hj) (norm_nonneg _)
    _ = (∑ j, ‖K i j‖) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [tsum_fintype] using (hK i).2) hb

/-- A weighted row bound controls a field growing at a smaller exponential rate. -/
theorem weighted_action_bound {I J : Type} [Fintype J] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : I → J → ℝ} {v : J → V}
    {d : I → J → ℝ} {a r c b : ℝ} (hK : KernelLe d a K r c) (hb : 0 ≤ b)
    (i : I) (hv : ∀ j, K i j ≠ 0 → ‖v j‖ ≤ Real.exp (a * d i j) * b) :
    ‖∑ j, K i j • v j‖ ≤ r * b := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, (Real.exp (a * d i j) * ‖K i j‖) * b := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      by_cases hj : K i j = 0
      · simp [hj]
      · have h := mul_le_mul_of_nonneg_left (hv j hj) (norm_nonneg (K i j))
        convert h using 1
        ring
    _ = (∑ j, Real.exp (a * d i j) * ‖K i j‖) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [tsum_fintype] using (hK.1 i).2) hb

/-- The sum of the indicator of a subset, multiplied by a constant. -/
theorem sum_indicator_const {I : Type} [DecidableEq I] (S T : Finset I) (hT : T ⊆ S) (b : ℝ) :
    ∑ i ∈ S, (if i ∈ T then b else 0) = b * T.card := by
  rw [← Finset.sum_filter]
  have he : S.filter (· ∈ T) = T := by
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hT h, h⟩⟩
  rw [he, Finset.sum_const, nsmul_eq_mul, mul_comm]

end SigmaModel.ObsEnergyLower


