module

public import SigmaModel.Proofs.Obs.Trace.Telescoping

/-! Uniform centering error from absolute row and column sums (L908-L913). -/

public section

open scoped Matrix

namespace SigmaModel.ObsTrace
open ObsTorus ObsFold PeriodQuotient

theorem center_error {X : Type} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ)
    {b : ℝ} (hr : ∀ x, ∑ y, |S x y| ≤ b)
    (hc : ∀ y, ∑ x, |S x y| ≤ b) (x : X) :
    |(centerMatrix X * S * centerMatrix X) x x - S x x| ≤
      3 * ((Fintype.card X : ℝ)⁻¹ * b) := by
  let J := meanMatrix X
  let N := (Fintype.card X : ℝ)
  have : Nonempty X := ⟨x⟩
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hJS (u v : X) : |(J * S) u v| ≤ N⁻¹ * b := by
    change |∑ z, N⁻¹ * S z v| ≤ _
    rw [← Finset.mul_sum, abs_mul, abs_of_pos (inv_pos.mpr hN)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (hc v))
      (inv_nonneg.mpr hN.le)
  have hSJ (u v : X) : |(S * J) u v| ≤ N⁻¹ * b := by
    change |∑ z, S u z * N⁻¹| ≤ _
    rw [← Finset.sum_mul, abs_mul, abs_of_pos (inv_pos.mpr hN), mul_comm]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (hr u))
      (inv_nonneg.mpr hN.le)
  have hJSJ (u v : X) : |(J * S * J) u v| ≤ N⁻¹ * b := by
    change |∑ z, (J * S) u z * N⁻¹| ≤ _
    rw [← Finset.sum_mul, abs_mul, abs_of_pos (inv_pos.mpr hN)]
    calc
      _ ≤ (∑ z : X, N⁻¹ * b) * N⁻¹ :=
        mul_le_mul_of_nonneg_right
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => hJS u z))
          (inv_nonneg.mpr hN.le)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change N * (N⁻¹ * b) * N⁻¹ = _
        rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, mul_comm]
  have he : centerMatrix X * S * centerMatrix X = S - J * S - S * J + J * S * J := by
    change (1 - J) * S * (1 - J) = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    abel
  rw [he]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  rw [show S x x - (J * S) x x - (S * J) x x + (J * S * J) x x - S x x =
    -((J * S) x x) - (S * J) x x + (J * S * J) x x by ring]
  calc
    _ ≤ |-((J * S) x x) - (S * J) x x| + |(J * S * J) x x| := abs_add_le _ _
    _ ≤ |(J * S) x x| + |(S * J) x x| + |(J * S * J) x x| := by
      gcongr
      simpa only [abs_neg] using abs_sub (-((J * S) x x)) ((S * J) x x)
    _ ≤ _ := by linarith only [hJS x x, hSJ x x, hJSJ x x]

namespace TraceTower
variable (D : TraceTower) (X : TorusChain)

theorem foldedVariance_abs {j k h : ℕ} (hX : X.IsCompatible D.grid j) (hh : k + h < j) :
    (∀ x, ∑ y, |D.foldedVariance X k h x y| ≤ (D.L : ℝ) ^ (2 * h) * D.B * D.M * D.B) ∧
    (∀ y, ∑ x, |D.foldedVariance X k h x y| ≤ (D.L : ℝ) ^ (2 * h) * D.B * D.M * D.B) := by
  let P := fineSites (X.per k) (X.per (k + h)) (ordinaryGrid_isLawful D.φ (pow_pos D.side_pos h))
    (LiftBandFine.coarse_pow D.φ D.L X hX k h hh.le)
  have hw := P.fold_bound P (d' := fun _ _ => 0) D.rate_pos.le (D.variance_invariant X hX hh)
    (fun _ _ => euclNorm_nonneg _) (D.variance_weighted k h)
  have hrow : (D.B * D.M) * ((D.L : ℝ) ^ (2 * h) * D.B) =
      (D.L : ℝ) ^ (2 * h) * D.B * D.M * D.B := by ring
  constructor
  · intro x
    have hx := (hw.1 x).2
    simp only [mul_zero, Real.exp_zero, one_mul, Real.norm_eq_abs, tsum_fintype] at hx
    rw [← hrow]
    exact hx
  · intro y
    have hy := (hw.2 y).2
    simp only [mul_zero, Real.exp_zero, one_mul, Real.norm_eq_abs, tsum_fintype] at hy
    exact hy

theorem contribution_error {j k h : ℕ} [∀ i, DecidableEq (X.Grp i)]
    (hX : X.IsCompatible D.grid j) (hh : k + h < j) (x : X.Grp k) :
    |GreenFamily.contribution D X k h x x - D.foldedVariance X k h x x| ≤
      3 * ((Fintype.card (X.Grp k) : ℝ)⁻¹ * ((D.L : ℝ) ^ (2 * h) * D.B * D.M * D.B)) := by
  obtain ⟨hr,hc⟩ := D.foldedVariance_abs X hX hh
  exact center_error _ hr hc x

end TraceTower
end SigmaModel.ObsTrace
