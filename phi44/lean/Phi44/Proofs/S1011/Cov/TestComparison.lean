module

public import Phi44.Proofs.S1011.Cov.TorusTests
public import Phi44.Proofs.S1011.Cov.AliasSymbol

/-! The finite-torus comparison tested against a continuous nonnegative function
of the coarse momentum, as in paper lines 3081–3083. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus

/-- The factor on the spin spectral measure after transferring the coarse test to the fine torus. -/
@[expose] public noncomputable def covariance_spinTest (s : ℕ)
    (ϑ : C(UnitAddTorus (Fin 4), ℝ)) : C(UnitAddTorus (Fin 4), ℝ) :=
  ⟨fun p => ϑ (s • p) * covariance_torusBlockWeight s p * covariance_torusSmoothing p ^ 2,
    ((ϑ.continuous.comp (continuous_nsmul s)).mul
      (covariance_torusBlockWeight s).continuous).mul (covariance_torusSmoothing.continuous.pow 2)⟩

/-- The fine-grid noise and reference covariance tested on the same region.
A positive floor on the denominator extends the expression through the zero
mode, where the test is zero. -/
@[expose] public noncomputable def covariance_referenceTest (s : ℕ) (δ ν t : ℝ)
    (ϑ : C(UnitAddTorus (Fin 4), ℝ)) (hδ : 0 < δ) (hν : 0 < ν) (ht : 0 ≤ t) :
    C(UnitAddTorus (Fin 4), ℝ) :=
  ⟨fun p =>
    let B := covariance_torusSmoothing p
    ϑ (s • p) * covariance_torusBlockWeight s p *
      (B / 64 - ((s : ℝ) ^ 2 * B) / (ν * max δ ((s : ℝ) ^ 2 * covariance_torusDispersion p) + t * B)),
    by
      have hB := covariance_torusSmoothing.continuous
      have hden : Continuous (fun p => ν * max δ ((s : ℝ) ^ 2 * covariance_torusDispersion p) +
          t * covariance_torusSmoothing p) :=
        (continuous_const.mul (continuous_const.max
          (continuous_const.mul covariance_torusDispersion.continuous))).add (continuous_const.mul hB)
      refine ((ϑ.continuous.comp (continuous_nsmul s)).mul
        (covariance_torusBlockWeight s).continuous).mul
          ((hB.div_const _).sub ((continuous_const.mul hB).div hden fun p => ?_))
      have h₁ := mul_pos hν (hδ.trans_le (le_max_left _ ((s : ℝ) ^ 2 * covariance_torusDispersion p)))
      have h₂ := mul_nonneg ht ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans
        (covariance_torusSmoothing_bounds p).1)
      exact (add_pos_of_pos_of_nonneg h₁ h₂).ne'⟩

/-- With the normalization in line 3083, the signed tested difference is
`s²` times the sum of the spectral measure test and the reference grid average. -/
public theorem covariance_grid_test_identity {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (mass g δ ν t : ℝ) (hδ : 0 < δ) (hν : 0 < ν) (ht : 0 ≤ t)
    (ϑ : C(UnitAddTorus (Fin 4), ℝ))
    (hcut : ∀ p, ϑ p ≠ 0 → δ ≤ covariance_torusDispersion p) :
    let V (j : TorusSite N) (k : Fin 4 → Fin s) :=
      ∫ φ, ‖wave (covariance_aliasIndex j k) φ‖ ^ 2 ∂torusGibbs (s * N) mass g
    let B (j : TorusSite N) (k : Fin 4 → Fin s) :=
      1 - omegaSymbol (aliasMomentum s (torusMomentum j) k) / 64
    (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N, ϑ (covariance_momentumQuotient (torusMomentum j)) *
      ((s : ℝ)⁻¹ ^ 2 * ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 *
        ((B j k) ^ 2 * V j k + B j k / 64 - ((s : ℝ) ^ 2 * B j k) /
          (ν * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s (torusMomentum j) k) + t * B j k))) =
    (s : ℝ) ^ 2 * (
      (∫ p, covariance_spinTest s ϑ p ∂(covariance_spinSpectrum (s * N) mass g : Measure _)) +
      ((↑(s * N) : ℝ)⁻¹) ^ 4 * ∑ l : TorusSite (s * N),
        covariance_referenceTest s δ ν t ϑ hδ hν ht (covariance_momentumQuotient (torusMomentum l))) := by
  intro V B
  rw [covariance_spinSpectrum_integral]
  rw [← covariance_sum_aliasGrid, ← covariance_sum_aliasGrid, ← mul_add]
  have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hscale : (s : ℝ) ^ 2 * ((↑(s * N) : ℝ)⁻¹) ^ 4 = (N : ℝ)⁻¹ ^ 4 * (s : ℝ)⁻¹ ^ 2 := by
    rw [Nat.cast_mul, mul_inv, mul_pow]
    field_simp
  rw [← mul_assoc, hscale, mul_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  let p := covariance_momentumQuotient (torusMomentum (covariance_aliasIndex j k))
  let q := covariance_momentumQuotient (torusMomentum j)
  have hpq : s • p = q := covariance_momentum_folding j k
  have hB : covariance_torusSmoothing p = B j k := by
    dsimp only [p, B]
    rw [covariance_aliasIndex_momentum, covariance_torusSmoothing_eval]
  have hf : covariance_torusBlockWeight s p = aliasF s (torusMomentum j) k ^ 2 := by
    dsimp only [p]
    rw [covariance_aliasIndex_momentum, covariance_torusBlockWeight_eval s hs]
  have hp : covariance_torusDispersion p = omegaSymbol (aliasMomentum s (torusMomentum j) k) := by
    dsimp only [p]
    rw [covariance_aliasIndex_momentum, covariance_torusDispersion_eval]
  change ϑ q * ((s : ℝ)⁻¹ ^ 2 * _) =
    (s : ℝ)⁻¹ ^ 2 * (covariance_spinTest s ϑ p * V j k + covariance_referenceTest s δ ν t ϑ hδ hν ht p)
  simp only [covariance_spinTest, covariance_referenceTest, ContinuousMap.coe_mk, hpq, hB, hf, hp]
  by_cases hz : ϑ q = 0
  · simp only [hz, zero_mul, zero_add, mul_zero]
  · have hδp := (hcut q hz).trans (hpq ▸ covariance_torusDispersion_fold_le s p)
    rw [hp] at hδp
    rw [max_eq_right hδp, mul_assoc ν]
    ring

end Phi44.Proofs
