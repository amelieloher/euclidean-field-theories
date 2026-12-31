module

public import SigmaModel.Proofs.Mass.AngleMoments.Gradient
public import SigmaModel.Proofs.Mass.AngleMoments.Geometry
public import SigmaModel.Statements.Mass.Angles

/-! L6343–L6347: upper estimates on the two centred angle functions. -/

public section

namespace SigmaModel.MassAngleMoments

open MeasureTheory FormCalc
open scoped ENNReal

variable {n R ℓ : ℕ} [NeZero R]

private theorem norm_smul_lp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : ℝ) (hc : 0 ≤ c) (f : X → ℝ) :
    lpNorm (fun x => c * f x) 2 μ = c * lpNorm f 2 μ := by
  change lpNorm (c • f) 2 μ = _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc]

private theorem complex_cls_bound {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]
    {f : Config (Site R R) n → ℝ} (hf : Continuous f) :
    ‖funCls (𝕜 := ℂ) μ (fun q => (f q : ℂ))‖ ≤ lpNorm f 2 μ := by
  have hc : Continuous (fun q => (f q : ℂ)) := Complex.continuous_ofReal.comp hf
  refine (funCls_norm_le hc).trans_eq ?_
  unfold lpNorm
  congr 1
  apply eLpNorm_congr_norm_ae hc.aestronglyMeasurable hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => Complex.norm_real (f q)

variable {μ : Measure (Config (Site R R) n)} [IsProbabilityMeasure μ]
variable {y : (MobOffset ℓ → Amb n) → Amb n}

omit [NeZero R] in
private theorem cell_continuous
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y) (o : Site R R) :
    Continuous (fun q : Config (Site R R) n => y (ambient (mobCellSpins o q))) :=
  hy.continuous.comp (continuous_ambient.comp
    (continuous_pi fun d => continuous_apply (mobSite o d)))

private theorem centre_mean {f : Config (Site R R) n → ℝ} (hf : Continuous f) :
    ∫ q, (f q - ∫ x, f x ∂μ) ∂μ = 0 := by
  rw [integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _), integral_const]
  simp

omit [NeZero R] in
private theorem raw_lpNorm (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y)
    (α : ℝ) (hα : 0 ≤ α) (o v : Site R R) :
    lpNorm (massAngleRaw y α o v ∘ ambient) 2 μ ≤
      1 + α * lpNorm (fun q => y (ambient (mobCellSpins o q)) -
        y (ambient (mobCellSpins (o + v) q))) 2 μ := by
  let D := fun q : Config (Site R R) n =>
    y (ambient (mobCellSpins o q)) - y (ambient (mobCellSpins (o + v) q))
  have hD : Continuous D := (cell_continuous hy o).sub (cell_continuous hy (o + v))
  calc
    _ ≤ lpNorm (fun q => 1 + α * ‖D q‖) 2 μ := by
      apply continuous_lpNorm_mono (continuous_const.add (hD.norm.const_mul α))
      intro q
      change |massChord α _ _| ≤ _
      rw [abs_of_nonneg (show 0 ≤ massChord α _ _ from Real.sqrt_nonneg _)]
      exact chord_le α hα _ _
    _ ≤ lpNorm (fun _ : Config (Site R R) n => (1 : ℝ)) 2 μ +
        lpNorm (fun q => α * ‖D q‖) 2 μ := continuous_lpNorm_add continuous_const
    _ = _ := by
      rw [norm_smul_lp μ α hα, lpNorm_norm hD.aestronglyMeasurable,
        lpNorm_const' (by norm_num) (by norm_num)]
      simp [D]

theorem centred_norm_bound (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y)
    (α : ℝ) (hα : 0 ≤ α) (o v : Site R R) :
    ‖funCls (𝕜 := ℂ) μ (fun q => (massAngleCentred μ y α o v (ambient q) : ℂ))‖ ≤
      2 * (1 + α * lpNorm (fun q => y (ambient (mobCellSpins o q)) -
        y (ambient (mobCellSpins (o + v) q))) 2 μ) := by
  have hf := (smooth_raw hy α o v).continuous.comp continuous_ambient
  refine (complex_cls_bound (hf.sub continuous_const)).trans ?_
  exact (lpNorm_centered_le hf).trans (mul_le_mul_of_nonneg_left
    (raw_lpNorm hy α hα o v) (by norm_num))

omit [NeZero R] in
private theorem raw_difference (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y)
    (α : ℝ) (hα : 0 ≤ α) (o o' v : Site R R) :
    lpNorm (fun q => massAngleRaw y α o' v (ambient q) -
      massAngleRaw y α o v (ambient q)) 2 μ ≤
      α * (lpNorm (fun q => y (ambient (mobCellSpins o q)) -
        y (ambient (mobCellSpins o' q))) 2 μ +
      lpNorm (fun q => y (ambient (mobCellSpins (o + v) q)) -
        y (ambient (mobCellSpins (o' + v) q))) 2 μ) := by
  let D := fun q : Config (Site R R) n =>
    y (ambient (mobCellSpins o q)) - y (ambient (mobCellSpins o' q))
  let E := fun q : Config (Site R R) n =>
    y (ambient (mobCellSpins (o + v) q)) - y (ambient (mobCellSpins (o' + v) q))
  have hD : Continuous D := (cell_continuous hy o).sub (cell_continuous hy o')
  have hE : Continuous E := (cell_continuous hy (o + v)).sub (cell_continuous hy (o' + v))
  calc
    _ ≤ lpNorm (fun q => α * (‖D q‖ + ‖E q‖)) 2 μ := by
      apply continuous_lpNorm_mono ((hD.norm.add hE.norm).const_mul α)
      intro q
      change |massChord α _ _ - massChord α _ _| ≤ _
      rw [abs_sub_comm]
      exact chord_sub_le α hα _ _ _ _
    _ ≤ _ := by
      rw [norm_smul_lp μ α hα]
      apply mul_le_mul_of_nonneg_left _ hα
      exact (continuous_lpNorm_add hD.norm).trans_eq (by
        rw [lpNorm_norm hD.aestronglyMeasurable, lpNorm_norm hE.aestronglyMeasurable])

theorem centred_difference_bound (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y)
    (α : ℝ) (hα : 0 ≤ α) (o o' v : Site R R) :
    ‖funCls (𝕜 := ℂ) μ (fun q => (massAngleCentred μ y α o' v (ambient q) : ℂ)) -
      funCls μ (fun q => (massAngleCentred μ y α o v (ambient q) : ℂ))‖ ≤
      2 * α * (lpNorm (fun q => y (ambient (mobCellSpins o q)) -
        y (ambient (mobCellSpins o' q))) 2 μ +
      lpNorm (fun q => y (ambient (mobCellSpins (o + v) q)) -
        y (ambient (mobCellSpins (o' + v) q))) 2 μ) := by
  let f := massAngleRaw y α o v ∘ ambient
  let g := massAngleRaw y α o' v ∘ ambient
  have hf : Continuous f := (smooth_raw hy α o v).continuous.comp continuous_ambient
  have hg : Continuous g := (smooth_raw hy α o' v).continuous.comp continuous_ambient
  have hgc : Continuous (fun q => (massAngleCentred μ y α o' v (ambient q) : ℂ)) :=
    Complex.continuous_ofReal.comp (hg.sub continuous_const)
  have hfc : Continuous (fun q => (massAngleCentred μ y α o v (ambient q) : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.sub continuous_const)
  rw [← funCls_sub hgc hfc]
  have he : (fun q => (massAngleCentred μ y α o' v (ambient q) : ℂ) -
      (massAngleCentred μ y α o v (ambient q) : ℂ)) =
      fun q => ((g q - f q - ∫ x, g x - f x ∂μ : ℝ) : ℂ) := by
    funext q
    rw [integral_sub (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    unfold massAngleCentred f g
    dsimp only [Function.comp_apply]
    push_cast
    ring
  rw [he]
  refine (complex_cls_bound ((hg.sub hf).sub continuous_const)).trans ?_
  refine (lpNorm_centered_le (hg.sub hf)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (raw_difference hy α hα o o' v) (by norm_num)

theorem centred_gradient_bound (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y)
    (hℓ : ℓ ≤ R) (α : ℝ) (hα : 0 ≤ α) (o v : Site R R) :
    ‖cls (𝕜 := ℝ) μ (massDifferential (massAngleCentred μ y α o v))‖ ≤
      2 * α * (lpNorm (cellJacNorm y o) 2 μ + lpNorm (cellJacNorm y (o + v)) 2 μ) := by
  have hc := continuous_differential (smooth_centred hy α o v μ)
  have h₁ := continuous_jacNorm hy o
  have h₂ := continuous_jacNorm hy (o + v)
  refine (cls_norm_le hc).trans ?_
  calc
    _ ≤ lpNorm (fun q => 2 * α * (cellJacNorm y o q + cellJacNorm y (o + v) q)) 2 μ :=
      continuous_lpNorm_mono ((h₁.add h₂).const_mul (2 * α))
        (differential_bound hy hℓ α hα o v μ)
    _ ≤ _ := by
      rw [norm_smul_lp μ (2 * α) (by positivity)]
      exact mul_le_mul_of_nonneg_left (continuous_lpNorm_add h₁) (by positivity)

theorem centred_mean_zero (hy : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) y)
    (α : ℝ) (o v : Site R R) :
    ∫ q, massAngleCentred μ y α o v (ambient q) ∂μ = 0 :=
  centre_mean ((smooth_raw hy α o v).continuous.comp continuous_ambient)

omit [NeZero R] [IsProbabilityMeasure μ] in
theorem centred_invariant
    (he : ∀ (A : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      y (ambient (rotConfig A q)) = A (y (ambient q)))
    (α : ℝ) (o v : Site R R) (A : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) :
    massAngleCentred μ y α o v (ambient (rotConfig A q)) =
      massAngleCentred μ y α o v (ambient q) := by
  unfold massAngleCentred massAngleRaw
  congr 1
  change massChord α (y (ambient (rotConfig A (mobCellSpins o q))))
    (y (ambient (rotConfig A (mobCellSpins (o + v) q)))) =
    massChord α (y (ambient (mobCellSpins o q))) (y (ambient (mobCellSpins (o + v) q)))
  rw [he, he]
  simp only [massChord, ← map_sub, LinearIsometryEquiv.norm_map]

end SigmaModel.MassAngleMoments
