module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Slopes.Bijection

/-! # The lengths of a good rate in the upper junction

Paper lines 7090–7092, 7175 and 7368. The length at the doubled rate is
at least half the good length at the original rate, and the far length
is below the cutoff.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.Upper

/-- The good rate at `κ/2` gives the length bounds used at rate `κ`. -/
theorem scales {M : ObsModel} (ha : M.IsAdmissible) {J : JunctionConstants}
    (hk : 1 ≤ J.k) (hΛ : 1 ≤ J.Λ) {T κ : ℝ} (hg : M.IsGoodRate J T (κ / 2)) :
    let ℓ := M.length (.ofReal T) κ
    let R := M.farLength J T κ
    0 < κ ∧ 4 * Real.exp (2 * J.Λ) * M.s₀ ≤ ℓ ∧ 4 * M.s₀ ≤ ℓ ∧
      ℓ ≤ M.slowLength J T κ ∧ M.slowLength J T κ ≤ R ∧
      ℓ ≤ M.midLength J T κ ∧ M.midLength J T κ ≤ R ∧ R ≤ T ∧ κ ≤ M.θ := by
  dsimp only
  have hΛ0 : 0 < J.Λ := zero_lt_one.trans_le hΛ
  have hκ : 0 < κ := by linarith only [hg.rate_pos]
  have he : 1 ≤ Real.exp (2 * J.Λ) := Real.one_le_exp (by linarith)
  have hT : 4 * M.s₀ ≤ T := by
    have hpos : 0 < M.length (.ofReal T) (κ / 2) :=
      (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) ha.s₀_pos).trans_le hg.length_ge
    have hT0 : 0 < T := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hΛ0.le _) h)) (hpos.trans_le hg.length_le)
    have hp : J.Λ ^ (-J.k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΛ (by linarith)
    have hle := hg.length_le.trans (mul_le_of_le_one_left hT0.le hp)
    nlinarith only [hg.length_ge, hle, mul_nonneg (sub_nonneg.mpr he) ha.s₀_pos.le, ha.s₀_pos]
  have hT' := ENNReal.ofReal_le_ofReal hT
  have hα : 1 ≤ M.α := by
    unfold ObsModel.α alphaExp
    linarith only [ha.ε_nonneg]
  have hα0 : 0 < M.α := zero_lt_one.trans_le hα
  have hp := lengthSlopes M ha (.ofReal T) hT' κ hκ
  have hp₂ := lengthSlopes M ha (.ofReal T) hT' (κ / 2) hg.rate_pos
  let ℓ := M.length (.ofReal T) κ
  let ℓ₂ := M.length (.ofReal T) (κ / 2)
  have hl : 0 < ℓ := hp.1
  have hl₂ : 0 < ℓ₂ := hp₂.1
  have hhalf : ℓ₂ ≤ 2 * ℓ := by
    apply le_of_not_gt
    intro h
    have h1 := Real.rpow_lt_rpow (by positivity : 0 ≤ 2 * ℓ) h hα0
    rw [Real.mul_rpow (by norm_num) hl.le] at h1
    have h2 : (2 : ℝ) ≤ 2 ^ M.α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα
    exact (not_lt_of_ge (hp.2.2.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hl.le _)))) h1
  have hlow : 4 * Real.exp (2 * J.Λ) * M.s₀ ≤ ℓ := by linarith only [hg.length_ge, hhalf]
  have hlow' : 4 * M.s₀ ≤ ℓ := by nlinarith only [hlow, mul_nonneg (sub_nonneg.mpr he) ha.s₀_pos.le]
  have hant := (lengthBijection M ha (.ofReal T) hT').2.1
  have hle : ℓ ≤ ℓ₂ := (hant hg.rate_pos hκ (half_lt_self hκ)).le
  have hfar : M.farLength J T κ ≤ T := by
    unfold ObsModel.farLength
    calc
      J.Λ ^ J.k * ℓ ≤ J.Λ ^ J.k * (J.Λ ^ (-J.k) * T) := mul_le_mul_of_nonneg_left (hle.trans hg.length_le) (Real.rpow_nonneg hΛ0.le _)
      _ = T := by rw [← mul_assoc, ← Real.rpow_add hΛ0, add_neg_cancel, Real.rpow_zero, one_mul]
  have hslow₁ : ℓ ≤ M.slowLength J T κ := by
    unfold ObsModel.slowLength
    exact le_mul_of_one_le_left hl.le (Real.one_le_rpow hΛ (by unfold junctionC₃; positivity))
  have hslow₂ : M.slowLength J T κ ≤ M.farLength J T κ := by
    unfold ObsModel.slowLength ObsModel.farLength
    apply mul_le_mul_of_nonneg_right _ hl.le
    apply Real.rpow_le_rpow_of_exponent_le hΛ
    norm_num [junctionC₃]
    linarith only [hk]
  have hR : ℓ ≤ M.farLength J T κ := hslow₁.trans hslow₂
  have hmid₁ : ℓ ≤ M.midLength J T κ := by
    unfold ObsModel.midLength
    rw [← Real.sqrt_sq hl.le]
    apply Real.sqrt_le_sqrt
    calc ℓ ^ 2 = ℓ * ℓ := sq _
      _ ≤ ℓ * M.farLength J T κ := mul_le_mul_of_nonneg_left hR hl.le
  have hmid₂ : M.midLength J T κ ≤ M.farLength J T κ := by
    unfold ObsModel.midLength
    have hR0 := hl.le.trans hR
    rw [Real.sqrt_le_iff]
    exact ⟨hR0, by simpa only [sq] using mul_le_mul_of_nonneg_right hR hR0⟩
  exact ⟨hκ, hlow, hlow', hslow₁, hslow₂, hmid₁, hmid₂, hfar,
    (hp.2.2.2.2.2.2.2.2.2.2 hlow').1.trans (hp.2.2.2.2.2.2.2.2.2.2 hlow').2⟩

end Phi44Eps.Proofs.Upper
