module

public import SigmaModel.Proofs.Step.Tail.RegionBudget

/-! Scalar majorants for the local mean envelope, L1818–L1823. -/

public section

namespace SigmaModel.StepTail

/-- A shared polynomial coefficient for the parent and the rescaled mean. -/
def parentMeanCoeff (Cgeom Cparent K : ℝ) : ℝ :=
  (Cparent + 9 ^ 8 * K + 1) * (Cgeom + 1) ^ 64

theorem parentMeanCoeff_one {Cgeom Cparent K : ℝ}
    (hg : 1 ≤ Cgeom) (hc : 1 ≤ Cparent) (hK : 1 ≤ K) :
    1 ≤ parentMeanCoeff Cgeom Cparent K := by
  unfold parentMeanCoeff
  have hpos : 0 ≤ (9 : ℝ) ^ 8 * K := by positivity
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))

theorem parent_mean_scalar_bounds {Cgeom Cparent K b H u : ℝ} (m : ℕ)
    (hg : 1 ≤ Cgeom) (hc : 1 ≤ Cparent) (hK : 1 ≤ K)
    (hb : 1 ≤ b) (hH : 1 ≤ H) (hu₁ : u ≤ 1) :
    let D := (Cgeom + 1) * b * H
    let R := parentMeanCoeff Cgeom Cparent K * b ^ (m + 64) * H ^ 64
    1 ≤ D ∧ Cparent * D ^ 64 ≤ R ∧ 9 ^ 8 * (K * b ^ m * u) * D ^ 64 ≤ R := by
  intro D R
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) hb) hH
  have hR_eq : R = (Cparent + 9 ^ 8 * K + 1) * b ^ m * D ^ 64 := by
    dsimp only [R, parentMeanCoeff, D]
    rw [pow_add, mul_pow, mul_pow]
    ac_rfl
  have hKbig : 0 ≤ K * b ^ m := by positivity
  have hpos : 0 ≤ (9 : ℝ) ^ 8 * K := by positivity
  have hc₁ : Cparent ≤ (Cparent + 9 ^ 8 * K + 1) * b ^ m := by
    refine (show Cparent ≤ Cparent + 9 ^ 8 * K + 1 by linarith).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)
  have hc₂ : 9 ^ 8 * (K * b ^ m * u) ≤ (Cparent + 9 ^ 8 * K + 1) * b ^ m := by
    calc
      _ ≤ 9 ^ 8 * (K * b ^ m * 1) := by gcongr
      _ ≤ _ := by
        nlinarith only [mul_nonneg (show 0 ≤ Cparent + 1 by linarith)
          (show 0 ≤ b ^ m by positivity)]
  rw [hR_eq]
  exact ⟨hD, mul_le_mul_of_nonneg_right hc₁ (by positivity),
    mul_le_mul_of_nonneg_right hc₂ (by positivity)⟩

theorem region_scale_bound {C M b H d : ℝ}
    (hC : 1 ≤ C) (hb : 1 ≤ b) (hH : 1 ≤ H) (hM : M ≤ b)
    (hd : d ≤ C * M * H) : 1 + d ≤ (C + 1) * b * H := by
  have hMH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM
    (zero_le_one.trans hC)) (zero_le_one.trans hH)
  nlinarith only [hd, hMH, one_le_mul_of_one_le_of_one_le hb hH]

end SigmaModel.StepTail
