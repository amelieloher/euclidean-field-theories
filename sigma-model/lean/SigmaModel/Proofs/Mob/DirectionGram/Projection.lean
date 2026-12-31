module

public import SigmaModel.Proofs.Mob.DirectionGram.Moment

/-! Operator norm estimates for direction projections at L5343–L5348. -/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobDirectionGram

/-- The rank-one operator has norm bounded by the product of the vector norms. -/
theorem rank_one_norm_le {n : ℕ} (u v : Amb n) :
    ‖vecMulVec (u : Fin n → ℝ) (v : Fin n → ℝ)‖ ≤ ‖u‖ * ‖v‖ := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖toEuclideanLin (vecMulVec u v) w‖ ≤ _
  have hdot : (v : Fin n → ℝ) ⬝ᵥ (w : Fin n → ℝ) = inner ℝ v w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have h : toEuclideanLin (vecMulVec u v) w = inner ℝ v w • u := by
    change WithLp.toLp 2 (vecMulVec u v *ᵥ (w : Fin n → ℝ)) = _
    rw [vecMulVec_mulVec, hdot, op_smul_eq_smul, WithLp.toLp_smul, WithLp.toLp_ofLp]
  rw [h, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (‖v‖ * ‖w‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- Projection matrices are Lipschitz on the closed unit ball. -/
theorem projection_diff_norm {n : ℕ} (u v : Amb n) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖mobProjection u - mobProjection v‖ ≤ 2 * ‖u-v‖ := by
  have he : mobProjection u - mobProjection v =
      -(vecMulVec (u-v : Amb n) u + vecMulVec v (u-v : Amb n)) := by
    ext i j
    simp [mobProjection, vecMulVec_apply]
    ring
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  have h₁ := rank_one_norm_le (u-v) u
  have h₂ := rank_one_norm_le v (u-v)
  calc
    _ ≤ ‖u-v‖ * ‖u‖ + ‖v‖ * ‖u-v‖ := add_le_add h₁ h₂
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (u-v)),
      mul_le_mul_of_nonneg_right hv (norm_nonneg (u-v))]

private theorem meanDir_norm_le {ι : Type*} {n : ℕ} (q : Config ι n) (S : Finset ι) :
    ‖meanDir q S‖ ≤ 1 := by
  unfold meanDir
  by_cases h : (∑ x ∈ S, (q x : Amb n)) = 0
  · simp [h]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem measurable_meanDir {ι : Type*} {n : ℕ} (S : Finset ι) :
    Measurable (fun q : Config ι n => meanDir q S) := by
  have hm : Measurable (fun q : Config ι n => ∑ x ∈ S, (q x : Amb n)) :=
    Finset.measurable_sum _ fun x _ => continuous_subtype_val.measurable.comp
      (measurable_pi_apply x)
  exact hm.norm.inv.smul hm

theorem adjacent_projection_moment {R W n : ℕ} [NeZero R] [NeZero W]
    (a : Site R W) (s : ℕ) (μ : Measure (Config (Site R W) n)) (p : ℝ≥0∞) :
    eLpNorm (fun q => mobProjection (meanDir q (square a s)) -
      mobProjection (mobRightDir a s q)) p μ ≤
    2 * eLpNorm (fun q => meanDir q (square a s) - mobRightDir a s q) p μ := by
  have hp : Continuous (mobProjection : Amb n → _) := by
    unfold mobProjection
    fun_prop
  have hm := (hp.measurable.comp (measurable_meanDir (square a s))).sub
    (hp.measurable.comp (measurable_meanDir (square (a + ((s : ZMod R), 0)) s)))
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := μ) (c := 2)
    (g := fun q => meanDir q (square a s) - mobRightDir a s q)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q =>
      projection_diff_norm _ _ (meanDir_norm_le q (square a s))
        (meanDir_norm_le q (square (a + ((s : ZMod R), 0)) s))) p
  simpa only [ENNReal.ofReal_ofNat, Pi.sub_def, Function.comp_def, mobRightDir] using h

end SigmaModel.MobDirectionGram
