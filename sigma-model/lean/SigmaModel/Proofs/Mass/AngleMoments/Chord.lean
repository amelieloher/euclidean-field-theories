module

public import SigmaModel.Defs.Mass.Tests
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! The smooth chord and its first derivative, L6285 and L6342–L6347. -/

public section

namespace SigmaModel.MassAngleMoments

open scoped InnerProductSpace
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}

theorem smooth_chord {u v : E → Amb n} (hu : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v) (α : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun q => massChord α (u q) (v q)) := by
  unfold massChord
  apply (contDiff_const.add (contDiff_const.mul ((hu.sub hv).norm_sq ℝ))).sqrt
  intro q
  positivity

private theorem chord_norm (α : ℝ) (u v : Amb n) :
    massChord α u v = ‖(WithLp.toLp 2 ((1 : ℝ), α • (u - v)) : WithLp 2 (ℝ × Amb n))‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (1 + α ^ 2 * ‖u - v‖ ^ 2) =
    Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖α • (u - v)‖ ^ 2)
  congr 1
  simp [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem chord_le (α : ℝ) (hα : 0 ≤ α) (u v : Amb n) :
    massChord α u v ≤ 1 + α * ‖u - v‖ := by
  rw [massChord, Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [mul_nonneg hα (norm_nonneg (u - v))]

theorem chord_sub_le (α : ℝ) (hα : 0 ≤ α) (u v u' v' : Amb n) :
    |massChord α u v - massChord α u' v'| ≤ α * (‖u - u'‖ + ‖v - v'‖) := by
  rw [chord_norm, chord_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← WithLp.toLp_sub, WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖(1 : ℝ) - 1‖ ^ 2 + ‖α • (u - v) - α • (u' - v')‖ ^ 2) ≤ _
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
  rw [Real.sqrt_sq (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hα
  rw [show u - v - (u' - v') = (u - u') - (v - v') by abel]
  exact norm_sub_le _ _

theorem chord_fderiv_le {u v : E → Amb n} {q d : E}
    (hu : DifferentiableAt ℝ u q) (hv : DifferentiableAt ℝ v q)
    (α : ℝ) (hα : 0 ≤ α) :
    |fderiv ℝ (fun x => massChord α (u x) (v x)) q d| ≤
      α * (‖fderiv ℝ u q d‖ + ‖fderiv ℝ v q d‖) := by
  have hp : 0 < 1 + α ^ 2 * ‖u q - v q‖ ^ 2 := by positivity
  have hd := (((hu.hasFDerivAt.sub hv.hasFDerivAt).norm_sq.const_mul (α ^ 2)).const_add
    1).sqrt hp.ne'
  rw [show fderiv ℝ (fun x => massChord α (u x) (v x)) q = _ from hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, innerSL_apply_apply, smul_eq_mul, Pi.sub_apply]
  let w := u q - v q
  let z := fderiv ℝ u q d - fderiv ℝ v q d
  let s := massChord α (u q) (v q)
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have hs' : α * ‖w‖ ≤ s := by
    dsimp [s, w, massChord]
    rw [Real.le_sqrt (by positivity) hp.le]
    nlinarith
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  change |(1 / (2 * s)) * (α ^ 2 * (2 * ⟪w, z⟫_ℝ))| ≤ _
  rw [show (1 / (2 * s)) * (α ^ 2 * (2 * ⟪w, z⟫_ℝ)) =
    α * (α / s) * ⟪w, z⟫_ℝ by field_simp]
  rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg (div_nonneg hα hs.le)]
  calc
    _ ≤ α * (α / s) * (‖w‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = α * ((α * ‖w‖) / s) * ‖z‖ := by ring
    _ ≤ α * 1 * ‖z‖ := by
      gcongr
      exact (div_le_one hs).2 hs'
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hα

end SigmaModel.MassAngleMoments
