module

public import SigmaModel.Proofs.Step.NominalFold.NominalBudget
public import SigmaModel.Proofs.Step.NominalFold.RestorationIndependence

/-! The scalar and scaled energy parts of nominal regularity (L2070–L2090). -/

public section

namespace SigmaModel.NominalFold

theorem nonpoly_budget {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : StepData}
    {e v : Amb n} (hf : IsFrame e v) (D : BulkPart 𝕜 n)
    {s C K : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hM : 0 < X.M') (hbig₀ : 1 ≤ X.big)
    (hu : X.u' ^ 2 ≤ 16 * X.eps ^ 2 * X.big ^ 2)
    (hd : |X.drop n| ≤ K * X.eps ^ 2)
    (hi : |X.increment n| ≤ K)
    (hE : let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
      R.energyRaw.IsLocal Periods.plane 8 X.u' ∧
        R.energyRaw.NormLe Periods.plane 8 X.M' X.u' s (C * X.u' ^ 2)) :
    let R := X.restoration D hf
    let F := R.nominal (X.drop n : 𝕜) (X.increment n : 𝕜) -
      R.polyRaw ((X.b : 𝕜) + (X.increment n : 𝕜))
    F.IsLocal Periods.plane 8 X.u' ∧
      F.NormLe Periods.plane 8 X.M' X.u' s
        ((Real.exp (2 * s) + 16 * C) * K * X.eps ^ 2 * X.big ^ 2) := by
  let R := X.restoration D hf
  have hR : R.energyRaw = (X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf).energyRaw :=
    X.restoration_energyRaw_eq hf D _
  have hE' : R.energyRaw.IsLocal Periods.plane 8 R.u ∧
      R.energyRaw.NormLe Periods.plane 8 R.M R.u s (C * X.u' ^ 2) := by
    rw [hR, show R.M = X.M' from rfl, show R.u = X.u' from rfl]
    exact hE
  have hM' : 0 < R.M := hM
  obtain ⟨hl, hb⟩ := R.nominal_nonpoly_tested (X.drop n : 𝕜) (X.increment n : 𝕜)
    hs hM' hE'.1 hE'.2
  change (R.nominal (X.drop n : 𝕜) (X.increment n : 𝕜) -
      R.polyRaw ((R.b : 𝕜) + (X.increment n : 𝕜))).IsLocal Periods.plane 8 R.u ∧
    (R.nominal (X.drop n : 𝕜) (X.increment n : 𝕜) -
      R.polyRaw ((R.b : 𝕜) + (X.increment n : 𝕜))).NormLe Periods.plane 8 R.M R.u s _
  refine ⟨hl, hb.mono_budget ?_⟩
  simp only [RCLike.norm_ofReal]
  have hbig : 1 ≤ X.big ^ 2 := one_le_pow₀ hbig₀
  have hA : Real.exp (2 * s) * (K * X.eps ^ 2) ≤
      Real.exp (2 * s) * (K * X.eps ^ 2) * X.big ^ 2 :=
    le_mul_of_one_le_right (by positivity) hbig
  have hB : K * (C * X.u' ^ 2) ≤ K * (C * (16 * X.eps ^ 2 * X.big ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hC)
      (zero_le_one.trans hK)
  calc
    _ ≤ Real.exp (2 * s) * (K * X.eps ^ 2) + K * (C * X.u' ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_right hi (by positivity))
    _ ≤ _ := add_le_add hA hB
    _ = _ := by ring

end SigmaModel.NominalFold
