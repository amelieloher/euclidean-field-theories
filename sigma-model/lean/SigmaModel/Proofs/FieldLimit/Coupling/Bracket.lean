module

public import SigmaModel.Statements.FieldLimit.Coupling
public import SigmaModel.Proofs.Bg.Paths.Completion.Matrix
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Bracket perturbation, L8205–L8223. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel
namespace FieldCouplingProof

/-- The Hilbert–Schmidt norm of a rank-one real matrix. -/
theorem completionHS_vecMulVec {n : ℕ} (v w : Amb n) :
    Bg.completionHS (Matrix.vecMulVec v w) = ‖v‖ * ‖w‖ := by
  simp only [Bg.completionHS, Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

theorem completionHS_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Bg.completionHS (c • A) = |c| * Bg.completionHS A := by
  simp only [Bg.completionHS, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem completionHS_measurable (n : ℕ) :
    Measurable (Bg.completionHS : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  unfold Bg.completionHS
  fun_prop

/-- Changing the direction in a projection with vectors of norm at most one. -/
theorem projection_change_hs {n : ℕ} (v E : Amb n) (hv : ‖v‖ ≤ 1) (hE : ‖E‖ = 1) :
    Bg.completionHS (mobProjection v - mobProjection E) ≤ 2 * ‖v - E‖ := by
  have h : mobProjection v - mobProjection E =
      Matrix.vecMulVec (E - v : Amb n) E + Matrix.vecMulVec v (E - v : Amb n) := by
    ext i j
    simp only [mobProjection, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      PiLp.sub_apply]
    ring
  rw [h]
  calc
    _ ≤ Bg.completionHS (Matrix.vecMulVec (E - v : Amb n) E) +
        Bg.completionHS (Matrix.vecMulVec v (E - v : Amb n)) :=
      Bg.GaussCompletion.completionHS_add _ _
    _ = ‖v - E‖ + ‖v‖ * ‖v - E‖ := by
      rw [completionHS_vecMulVec, completionHS_vecMulVec, norm_sub_rev E v, hE, mul_one]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hv (norm_nonneg (v - E))]

private theorem measurable_projection {n : ℕ} :
    Measurable (mobProjection : Amb n → Matrix (Fin n) (Fin n) ℝ) := by
  unfold mobProjection
  fun_prop

private theorem projection_change_lp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (v E : Ω → Amb n) (hv : Measurable v)
    (hE : Measurable E) (hunit : ∀ᵐ q ∂μ, ‖v q‖ ≤ 1 ∧ ‖E q‖ = 1)
    (I B : ℝ) (_hB : 0 ≤ B) (hbound : eLpNorm (v - E) 2 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun q => Bg.completionHS ((2 * I) • (mobProjection (v q) -
      mobProjection (E q)))) 1 μ ≤ ENNReal.ofReal (4 * Real.sqrt n * |I| * B) := by
  let c := 4 * Real.sqrt (n : ℝ) * |I|
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmeas : Measurable (fun q => Bg.completionHS ((2 * I) •
      (mobProjection (v q) - mobProjection (E q)))) := by
    apply (completionHS_measurable n).comp
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    exact measurable_const.mul
      (((Matrix.measurable_iff.mp measurable_projection i j).comp hv).sub
        ((Matrix.measurable_iff.mp measurable_projection i j).comp hE))
  have hmono : ∀ᵐ q ∂μ, ‖Bg.completionHS ((2 * I) •
      (mobProjection (v q) - mobProjection (E q)))‖ ≤ ‖c • ‖v q - E q‖‖ := by
    filter_upwards [hunit] with q hq
    have hn : 1 ≤ n := by
      by_contra hn
      have he : n = 0 := by omega
      subst n
      have h : E q = 0 := Subsingleton.elim _ _
      simp [h] at hq
    have hsn : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    rw [Real.norm_of_nonneg (show 0 ≤ Bg.completionHS _ from Real.sqrt_nonneg _),
      norm_smul, Real.norm_of_nonneg hc,
      Real.norm_of_nonneg (norm_nonneg _), completionHS_smul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * |I|) * (2 * ‖v q - E q‖) :=
        mul_le_mul_of_nonneg_left (projection_change_hs _ _ hq.1 hq.2) (by positivity)
      _ ≤ c * ‖v q - E q‖ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp [c]
        nlinarith [mul_le_mul_of_nonneg_right hsn (abs_nonneg I)]
  calc
    _ ≤ eLpNorm (c • (fun q => ‖v q - E q‖)) 1 μ :=
      eLpNorm_mono_ae hmeas.aestronglyMeasurable hmono
    _ = ENNReal.ofReal c * eLpNorm (v - E) 1 μ := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hc]
      congr 1
      exact eLpNorm_norm _ (hv.sub hE).aestronglyMeasurable
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal B :=
      mul_le_mul' le_rfl ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans hbound)
    _ = _ := by rw [← ENNReal.ofReal_mul hc]

end FieldCouplingProof

open FieldCouplingProof in
theorem FieldCouplingBracket.proof : FieldCouplingBracket.Stmt := by
  intro Ω _ μ _ n v E hv hE hunit Γ I A B hΓ hA hB hΓbound hdir
  let f := fun q => Bg.completionHS (Γ q - (2 * I) • mobProjection (v q))
  let g := fun q => Bg.completionHS ((2 * I) • (mobProjection (v q) - mobProjection (E q)))
  have hmeas : Measurable (fun q => Bg.completionHS (Γ q - (2 * I) • mobProjection (E q))) := by
    apply (completionHS_measurable n).comp
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Matrix.measurable_iff.mp hΓ i j).sub
      (measurable_const.mul ((Matrix.measurable_iff.mp measurable_projection i j).comp hE))
  have hpoint (q : Ω) : ‖Bg.completionHS (Γ q - (2 * I) • mobProjection (E q))‖ ≤
      ‖(f + g) q‖ := by
    rw [Real.norm_of_nonneg (show 0 ≤ Bg.completionHS _ from Real.sqrt_nonneg _)]
    change _ ≤ ‖f q + g q‖
    rw [Real.norm_of_nonneg (show 0 ≤ f q + g q from
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have heq : Γ q - (2 * I) • mobProjection (E q) =
        (Γ q - (2 * I) • mobProjection (v q)) +
          (2 * I) • (mobProjection (v q) - mobProjection (E q)) := by
      rw [smul_sub]
      abel
    rw [heq]
    exact Bg.GaussCompletion.completionHS_add _ _
  calc
    _ ≤ eLpNorm (f + g) 1 μ :=
      eLpNorm_mono_ae hmeas.aestronglyMeasurable (ae_of_all _ hpoint)
    _ ≤ eLpNorm f 1 μ + eLpNorm g 1 μ := eLpNorm_add_le le_rfl
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal (4 * Real.sqrt n * |I| * B) :=
      add_le_add hΓbound (projection_change_lp μ n v E hv hE hunit I B hB hdir)
    _ = _ := (ENNReal.ofReal_add hA (by positivity)).symm

end SigmaModel
