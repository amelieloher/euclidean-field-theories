module

public import SigmaModel.Proofs.Mob.Residual.Trial
public import SigmaModel.Proofs.Mob.Residual.Conditional
public import SigmaModel.Proofs.Tools.SphereBasics.Fibres

/-! # Residual estimate from the direction and Gram errors, L5366–L5372. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel.MobResidualProof

open FormCalc

private theorem rotation_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : soNormSq A ≤ 1) (u : Amb n) :
    ‖Matrix.toEuclideanLin A u‖ ≤ 2 * ‖u‖ := by
  have h := rotation_sq_le A u
  have h' := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖u‖)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [h, h', sq_nonneg ‖u‖]

private theorem pairing_error {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : soNormSq A ≤ 1) (e y : Amb n) (he : ‖e‖ = 1) :
    let v := Matrix.toEuclideanLin A e
    ‖v‖ ^ 2 - 4 * ‖y - e‖ ≤ ⟪v, Matrix.toEuclideanLin A y⟫_ℝ := by
  intro v
  have hv : ‖v‖ ≤ 2 := by simpa [v, he] using rotation_bound A hA e
  have h := abs_real_inner_le_norm v (Matrix.toEuclideanLin A (y - e))
  have h' := mul_le_mul_of_nonneg hv (rotation_bound A hA (y - e))
    (norm_nonneg _) (by positivity)
  have hb := (neg_le_abs _).trans (h.trans h')
  rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq] at hb
  change -(_ - ‖v‖ ^ 2) ≤ 2 * (2 * ‖y - e‖) at hb
  linarith

private theorem gram_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hskew : A.transpose = -A) (hA : soNormSq A ≤ 1)
    (e : Amb n) (he : ‖e‖ = 1) (G : Matrix (Fin n) (Fin n) ℝ) :
    let v := Matrix.toEuclideanLin A e
    ⟪v, Matrix.toEuclideanLin G v⟫_ℝ ≤ ‖v‖ ^ 2 + 4 * ‖G - mobProjection e‖ := by
  intro v
  have hv : ‖v‖ ≤ 2 := by simpa [v, he] using rotation_bound A hA e
  have hv2 : ‖v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg v]
  have h := (le_abs_self _).trans (gram_error G (mobProjection e) v)
  rw [projection_quad e v (skew_inner_zero A hskew e)] at h
  have h' := mul_le_mul_of_nonneg_left hv2 (norm_nonneg (G - mobProjection e))
  linarith

/-- The two conditional integral bounds for a fixed exterior and rotation.
The two error functions are the integrands in L5370. -/
theorem conditional_trial_bounds {R n L : ℕ} [NeZero R] [NeZero L]
    (hn : 0 < n) (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ) (j : ℕ)
    (a : Site R R) (hs : 2 * L ^ j ≤ R)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDirection (n := n) (L := L) ρ c B j))
    (η : Config (Site R R) n) (hunit : ‖mobRightDir a (L ^ j) η‖ = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hskew : A.transpose = -A) (hA : soNormSq A ≤ 1) :
    let Q := square a (L ^ j)
    let ν := condLaw β Q η
    let e := mobRightDir a (L ^ j) η
    let v := Matrix.toEuclideanLin A e
    let y := mobDirection (n := n) (L := L) ρ c B j
    let G := mobGram (B j / β) y
    let f := fun q => ‖y (ambient (mobCellSpins a q)) - mobRightDir a (L ^ j) q‖
    let g := fun q => ‖G (mobCellSpins a q) - mobProjection (mobRightDir a (L ^ j) q)‖
    let X := ∫ q, f (glue Q q η) ∂ν
    let Z := ∫ q, g (glue Q q η) ∂ν
    ‖v‖ ^ 2 - 4 * X ≤ ∫ q, ⟪v, Matrix.toEuclideanLin A
      (mobBoxDirection ρ c B j a (ambient q))⟫_ℝ ∂ν ∧
      (∫ q, ⟪v, Matrix.toEuclideanLin (G (mobCellSpins a (glue Q q η))) v⟫_ℝ ∂ν) ≤
        ‖v‖ ^ 2 + 4 * Z := by
  intro Q ν e v y G f g X Z
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  let z := fun q : Config Q n => y (ambient (mobCellSpins a (glue Q q η)))
  let H := fun q : Config Q n => G (mobCellSpins a (glue Q q η))
  have hc := (continuous_cellSpins (n := n) (s := L ^ j) a).comp (continuous_glue Q η)
  have ha : Continuous (ambient : Config (MobOffset (L ^ j)) n → MobOffset (L ^ j) → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hz : Continuous z := hy.continuous.comp (ha.comp hc)
  have hH : Continuous H := (continuous_mobGram _ y hy).comp hc
  have hbox (q : Config Q n) : mobBoxDirection ρ c B j a (ambient q) = z q := by
    rw [boxDirection_eq ρ c B j a (by omega : L ^ j ≤ R)]
    exact congrArg y (cellRead_ambient a (by omega : L ^ j ≤ R) η q)
  have hf (q : Config Q n) : f (glue Q q η) = ‖z q - e‖ := by
    dsimp only [f, z, e]
    rw [rightDir_glue a hs η q]
  have hg (q : Config Q n) : g (glue Q q η) = ‖H q - mobProjection e‖ := by
    dsimp only [g, H, e]
    rw [rightDir_glue a hs η q]
  have hi (F : Config Q n → ℝ) (hF : Continuous F) : Integrable F ν :=
    Tools.integrable_continuous_config hF
  constructor
  · have hI : (∫ q, ‖v‖ ^ 2 - 4 * ‖z q - e‖ ∂ν) ≤
        ∫ q, ⟪v, Matrix.toEuclideanLin A (z q)⟫_ℝ ∂ν := integral_mono (μ := ν)
      (hi _ (continuous_const.sub (continuous_const.mul (hz.sub continuous_const).norm)))
      (hi _ (continuous_const.inner (𝕜 := ℝ)
        ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp hz)))
      (fun q => pairing_error A hA e (z q) hunit)
    have hzI : Integrable (fun q => ‖z q - e‖) ν := hi _ (hz.sub continuous_const).norm
    rw [integral_sub (integrable_const (‖v‖ ^ 2)) (hzI.const_mul 4),
      integral_const, integral_const_mul] at hI
    simp [Measure.real] at hI
    simp_rw [hbox]
    simp only [X, hf]
    linarith only [hI]
  · let M := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
    have hclm : Continuous (fun q => M (H q)) :=
      M.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp hH
    have hact : Continuous (fun q => Matrix.toEuclideanLin (H q) v) :=
      hclm.clm_apply continuous_const
    have hI : (∫ q, ⟪v, Matrix.toEuclideanLin (H q) v⟫_ℝ ∂ν) ≤
        ∫ q, ‖v‖ ^ 2 + 4 * ‖H q - mobProjection e‖ ∂ν :=
      integral_mono (μ := ν) (hi _ (continuous_const.inner (𝕜 := ℝ) hact))
      (hi _ (continuous_const.add (continuous_const.mul (hH.sub continuous_const).norm)))
      (fun q => gram_upper A hskew hA e hunit (H q))
    have hHI : Integrable (fun q => ‖H q - mobProjection e‖) ν :=
      hi _ (hH.sub continuous_const).norm
    rw [integral_add (integrable_const (‖v‖ ^ 2)) (hHI.const_mul 4),
      integral_const, integral_const_mul] at hI
    simp [Measure.real] at hI
    simpa only [Z, hg] using hI

end SigmaModel.MobResidualProof
