module

public import SigmaModel.Proofs.Mob.Telescope.Derivative
public import SigmaModel.Proofs.Mob.Normalizer.Normalizer
public import SigmaModel.Proofs.Mob.NormalizerDerivative.Derivative
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Local derivative comparison for MobDerivativeTelescope, L5308–L5311 and L5337. -/

public section

namespace SigmaModel.MobTelescope

open scoped Matrix.Norms.L2Operator

theorem projection_norm_le {n : ℕ} (e : Amb n) (he : ‖e‖ ≤ 1) :
    ‖mobProjection e‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  have h : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (mobProjection e) w =
      w - inner ℝ e w • e := by
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [mobProjection, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, WithLp.ofLp_sub,
      WithLp.ofLp_smul]
  rw [h, one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm w e]
  have he' : ‖e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e]
  nlinarith only [mul_nonneg (sq_nonneg (inner ℝ w e)) (sub_nonneg.mpr he'),
    sq_nonneg (inner ℝ w e)]

theorem meanDir_cases {ι : Type*} {n : ℕ} (q : Config ι n) (S : Finset ι) :
    meanDir q S = 0 ∨ ‖meanDir q S‖ = 1 := by
  unfold meanDir
  by_cases h : (∑ x ∈ S, (q x : Amb n)) = 0
  · simp [h]
  · right
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem meanDir_norm_le {ι : Type*} {n : ℕ} (q : Config ι n) (S : Finset ι) :
    ‖meanDir q S‖ ≤ 1 := by
  rcases meanDir_cases q S with h | h <;> simp [h]

/-- The difference between the true local adjoint and the projected one. -/
@[expose] noncomputable def localError {n : ℕ} (ρ : ℝ → ℝ) (c b : ℝ) (z e : Amb n) (m : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  adjointMatrix (fderiv ℝ (mobNormalize ρ c b) z) -
    (mobDenom ρ c b m)⁻¹ • mobProjection e

theorem localError_norm {n : ℕ} (ρ : ℝ → ℝ) (c b : ℝ) (z e : Amb n) (m : ℝ) :
    ‖localError ρ c b z e m‖ =
      ‖fderiv ℝ (mobNormalize ρ c b) z -
          (mobDenom ρ c b m)⁻¹ •
            Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (mobProjection e)‖ := by
  rw [← norm_adjointMatrix, adjointMatrix_sub, adjointMatrix_smul,
    adjointMatrix_projection]
  rfl

theorem localError_bound {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b : ℝ} (hc : 0 < c) (hb : 1 < b) (hsmall : 3 * c * mobEpsilon b < 1 / 2)
    (z e : Amb n) (m : ℝ) (he : ‖e‖ ≤ 1) :
    ‖localError ρ c b z e m‖ ≤ 4 := by
  have hN := (MobNormalizer.proof.2 n ρ hρ c b hc hb hsmall).2 z
  have hden := MobNormalizer.denom_lower hρ c b m
  have hpos : 0 < mobDenom ρ c b m := by linarith
  have hi : (mobDenom ρ c b m)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  have hD : ‖fderiv ℝ (mobNormalize ρ c b) z‖ ≤ 2 := hN.2.1.trans (by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - 3 * c * mobEpsilon b)]
    linarith)
  unfold localError
  refine (norm_sub_le _ _).trans ?_
  rw [norm_adjointMatrix, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  nlinarith only [hD, hi, mul_le_mul_of_nonneg_left (projection_norm_le e he)
    (inv_nonneg.mpr hpos.le)]

private theorem denom_le_one {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b r : ℝ} (ha : 0 ≤ c * mobEpsilon b) (hr : r ≤ 1) :
    mobDenom ρ c b r ≤ 1 := by
  have h := (MobNormalizer.denom_increment hρ c b hr).1
  rwa [MobNormalizer.denom_exact hρ ha (by linarith : 1 - 2 * c * mobEpsilon b ≤ 1)] at h

private theorem denom_mul_norm {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b : ℝ} (hsmall : 3 * c * mobEpsilon b < 1 / 2) (z : Amb n) :
    mobDenom ρ c b ‖z‖ * ‖mobNormalize ρ c b z‖ = ‖z‖ := by
  have hp : 0 < mobDenom ρ c b ‖z‖ :=
    (by linarith : 0 < 1 - 3 * c * mobEpsilon b).trans_le
      (MobNormalizer.denom_lower hρ c b ‖z‖)
  rw [mobNormalize, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

private theorem localError_zero {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b m : ℝ} {z : Amb n} (ha : 0 ≤ c * mobEpsilon b)
    (hz : ‖z‖ < 1 - 4 * c * mobEpsilon b) (hm : m ≤ 1 - 4 * c * mobEpsilon b) :
    localError ρ c b z 0 m = 0 := by
  have he : (mobNormalize ρ c b : Amb n → Amb n) =ᶠ[nhds z]
      fun w => (1 - 3 * c * mobEpsilon b)⁻¹ • w := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    rw [mobNormalize, MobNormalizer.denom_const hρ ha hw.le]
  have hd : fderiv ℝ (mobNormalize ρ c b) z =
      (1 - 3 * c * mobEpsilon b)⁻¹ • ContinuousLinearMap.id ℝ (Amb n) := by
    rw [Filter.EventuallyEq.fderiv_eq he]
    exact ((ContinuousLinearMap.id ℝ (Amb n)).hasFDerivAt.const_smul
      ((1 - 3 * c * mobEpsilon b)⁻¹ : ℝ)).fderiv
  unfold localError
  rw [hd, MobNormalizer.denom_const hρ ha hm, adjointMatrix_smul]
  have h : adjointMatrix (ContinuousLinearMap.id ℝ (Amb n)) = (1 : Matrix _ _ ℝ) := by
    have hmap : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) 1 =
        ContinuousLinearMap.id ℝ (Amb n) := map_one _
    rw [← hmap]
    simp [adjointMatrix]
  rw [h]
  simp [mobProjection]

/-- The narrower normalization supplies the lower length test using its own
direction error. This gives a pointwise comparison valid also at zero mean. -/
theorem localError_two_normalizations {n : ℕ} {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b : ℝ} (hc : 0 < c) (hb : 1 < b) (hsmall : 3 * c * mobEpsilon b < 1 / 2)
    (z z' v e : Amb n) (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (he : e = 0 ∨ ‖e‖ = 1) :
    ‖localError ρ c b z e ‖v‖‖ ≤
      (40 + 32 / (c * mobEpsilon b)) *
        (‖mobNormalize ρ c b z - e‖ + ‖mobNormalize ρ (c / 4) b z' - e‖ +
          ‖z - v‖ + ‖z' - v‖) := by
  let a := c * mobEpsilon b
  let S := ‖mobNormalize ρ c b z - e‖ + ‖mobNormalize ρ (c / 4) b z' - e‖ +
    ‖z - v‖ + ‖z' - v‖
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  have ha' : c / 4 * mobEpsilon b = a / 4 := by dsimp [a]; ring
  have hcut : 3 * a < 1 / 2 := by dsimp [a]; nlinarith
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have he' : ‖e‖ ≤ 1 := by rcases he with h | h <;> simp [h]
  change ‖localError ρ c b z e ‖v‖‖ ≤ (40 + 32 / a) * S
  by_cases hgood : S ≤ a / 8
  · rcases he with rfl | he
    · have hdn := denom_mul_norm hρ hsmall z
      have hdle := denom_le_one hρ ha.le hz
      have hzS : ‖z‖ ≤ S := by
        dsimp [S]
        simp only [sub_zero]
        nlinarith only [hdn, mul_le_of_le_one_left (norm_nonneg
          (mobNormalize ρ c b z)) hdle, norm_nonneg (mobNormalize ρ (c / 4) b z'),
          norm_nonneg (z - v), norm_nonneg (z' - v)]
      have hm := norm_sub_norm_le v z
      rw [norm_sub_rev v z] at hm
      have hdiff : ‖z - v‖ ≤ S := by
        dsimp [S]; linarith [norm_nonneg (mobNormalize ρ c b z - 0),
          norm_nonneg (mobNormalize ρ (c / 4) b z' - 0), norm_nonneg (z' - v)]
      have hzero := localError_zero hρ ha.le (z := z) (m := ‖v‖)
        (by dsimp [a] at *; nlinarith)
        (by dsimp [a] at *; nlinarith)
      rw [hzero, norm_zero]
      positivity
    · have hD := MobNormalizer.denom_lower hρ (c / 4) b ‖z'‖
      have hmul := denom_mul_norm hρ (c := c / 4) (b := b)
        (by rw [show 3 * (c / 4) * mobEpsilon b = 3 * a / 4 by ring_nf; rfl]
            ; linarith) z'
      have hnorm := norm_sub_norm_le e (mobNormalize ρ (c / 4) b z')
      rw [he, norm_sub_rev] at hnorm
      have hsmall' : ‖mobNormalize ρ (c / 4) b z' - e‖ ≤ S := by
        dsimp [S]; linarith [norm_nonneg (mobNormalize ρ c b z - e),
          norm_nonneg (z - v), norm_nonneg (z' - v)]
      have hzlo : 1 - 3 * a / 4 - S ≤ ‖z'‖ := by
        rw [show 3 * (c / 4) * mobEpsilon b = 3 * a / 4 by dsimp [a]; ring] at hD
        have hh := mul_le_mul_of_nonneg_right hD
          (norm_nonneg (mobNormalize ρ (c / 4) b z'))
        have hh' := mul_le_mul_of_nonneg_left
          (show 1 - S ≤ ‖mobNormalize ρ (c / 4) b z'‖ by linarith)
          (show 0 ≤ 1 - 3 * a / 4 by linarith)
        nlinarith only [hmul, hh, hh', mul_nonneg ha.le hS]
      have hm := norm_sub_norm_le z' v
      have hvlo : 1 - (3 / 2 : ℝ) * c * mobEpsilon b ≤ ‖v‖ := by
        rw [show (3 / 2 : ℝ) * c * mobEpsilon b = (3 / 2 : ℝ) * a by dsimp [a]; ring]
        have hdiff : ‖z' - v‖ ≤ S := by
          dsimp [S]; linarith [norm_nonneg (mobNormalize ρ c b z - e),
            norm_nonneg (mobNormalize ρ (c / 4) b z' - e), norm_nonneg (z - v)]
        linarith
      have hzrange : 1 - 2 * c * mobEpsilon b ≤ ‖z‖ := by
        have hh := norm_sub_norm_le v z
        rw [norm_sub_rev] at hh
        have hdiff : ‖z - v‖ ≤ S := by
          dsimp [S]; linarith [norm_nonneg (mobNormalize ρ c b z - e),
            norm_nonneg (mobNormalize ρ (c / 4) b z' - e), norm_nonneg (z' - v)]
        rw [show 2 * c * mobEpsilon b = 2 * a by dsimp [a]; ring]
        linarith
      have hNorm := (MobNormalizer.proof.2 n ρ hρ c b hc hb hsmall).2 z
      have hz_eq : z = ‖z‖ • mobNormalize ρ c b z := by
        rw [hNorm.2.2 hzrange, smul_smul, mul_inv_cancel₀ (by
          linarith : ‖z‖ ≠ 0), one_smul]
      have hdecomp : z - ‖v‖ • e =
          ‖z‖ • (mobNormalize ρ c b z - e) + (‖z‖ - ‖v‖) • e := by
        rw [smul_sub, sub_smul, ← hz_eq]
        abel
      have hds : ‖z - ‖v‖ • e‖ ≤ S := by
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg z),
          Real.norm_eq_abs, he, mul_one]
        have hd := abs_norm_sub_norm_le z v
        dsimp [S]
        linarith only [mul_le_of_le_one_left (norm_nonneg
          (mobNormalize ρ c b z - e)) hz, hd,
          norm_nonneg (mobNormalize ρ (c / 4) b z' - e), norm_nonneg (z' - v)]
      obtain ⟨C, hC, hC', hder⟩ := MobNormalizerDerivative.proof n ρ hρ c b hc hb hsmall
        z e ‖v‖ he hv hvlo (hds.trans (by change S ≤ a / 2; linarith))
      rw [localError_norm]
      exact hder.trans (by
        have h := mul_le_mul hC' hds (norm_nonneg _) (by norm_num : 0 ≤ (40 : ℝ))
        nlinarith only [h, mul_nonneg (show 0 ≤ 32 / a by positivity) hS])
  · have h := localError_bound hρ hc hb hsmall z e ‖v‖ he'
    have hmul : 4 ≤ 32 / a * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith
    exact h.trans (by nlinarith only [hmul, hS])

end SigmaModel.MobTelescope

