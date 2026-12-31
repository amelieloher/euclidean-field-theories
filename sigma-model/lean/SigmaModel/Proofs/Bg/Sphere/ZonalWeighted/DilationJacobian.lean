module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Jacobian of the graph dilation used at L3277–L3285

The ambient map preserves the radius and dilates the transverse projection.
-/

public section

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

variable {n : ℕ}

private theorem det_id_add_rankOne (l : Amb n →ₗ[ℝ] ℝ) (e : Amb n) :
    LinearMap.det (LinearMap.id + l.smulRight e) = 1 + l e := by
  classical
  let b := Module.finBasis ℝ (Amb n)
  have hmat : LinearMap.toMatrix b b (l.smulRight e) =
      Matrix.replicateCol Unit (b.repr e) * Matrix.replicateRow Unit (fun i => l (b i)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, hmat,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  calc
    _ = l (∑ i, (b.repr e) i • b i) := by
      simp only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = l e := congrArg l (b.sum_repr e)

private def projCLM (e : Sph n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)

@[expose] def radicand (e : Sph n) (t : ℝ) (z : Amb n) : ℝ :=
  height e z ^ 2 + (1 - t ^ 2) * ‖spinProj (e : Amb n) z‖ ^ 2

theorem radicand_pos (e : Sph n) {t : ℝ} (ht : |t| ≤ 1)
    {z : Amb n} (hz : 0 < height e z) : 0 < radicand e t z := by
  have ht' : t ^ 2 ≤ 1 := by
    have hh := abs_le.mp ht
    nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ 1 + t by linarith)]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hz)
    (mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _))

@[expose] def resize (e : Sph n) (t : ℝ) (z : Amb n) : Amb n :=
  Real.sqrt (radicand e t z) • (e : Amb n) + t • spinProj (e : Amb n) z

@[simp] theorem height_resize (e : Sph n) (t : ℝ) (z : Amb n) :
    height e (resize e t z) = Real.sqrt (radicand e t z) := by
  rw [resize, height_add, height_smul, height_smul, height_self, height_proj, mul_one, mul_zero,
    add_zero]

theorem proj_resize (e : Sph n) (t : ℝ) (z : Amb n) :
    spinProj (e : Amb n) (resize e t z) = t • spinProj (e : Amb n) z := by
  change resize e t z - height e (resize e t z) • (e : Amb n) = _
  rw [height_resize, resize, add_sub_cancel_left]

theorem radicand_eq (e : Sph n) (t : ℝ) (z : Amb n) :
    radicand e t z = ‖z‖ ^ 2 - t ^ 2 * ‖spinProj (e : Amb n) z‖ ^ 2 := by
  simp only [radicand, norm_sq_proj]
  ring

theorem norm_resize_of_nonneg (e : Sph n) {t : ℝ}
    {z : Amb n} (hz : 0 ≤ radicand e t z) : ‖resize e t z‖ = ‖z‖ := by
  have horth' : height e (t • spinProj (e : Amb n) z) = 0 := by
    rw [height_smul, height_proj, mul_zero]
  have hs : ‖resize e t z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [resize, norm_sq_axis_add e horth', Real.sq_sqrt hz, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, radicand_eq]
    ring
  nlinarith [norm_nonneg (resize e t z), norm_nonneg z]

theorem norm_resize (e : Sph n) {t : ℝ} (ht : |t| ≤ 1)
    {z : Amb n} (hz : 0 < height e z) : ‖resize e t z‖ = ‖z‖ :=
  norm_resize_of_nonneg e (radicand_pos e ht hz).le

theorem resize_smul (e : Sph n) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) (z : Amb n) :
    resize e t (r • z) = r • resize e t z := by
  have hh : radicand e t (r • z) = r ^ 2 * radicand e t z := by
    rw [radicand, radicand, height_smul, proj_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr]
    ring
  simp only [resize, hh, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, proj_smul, smul_add,
    smul_smul]
  rw [mul_comm t r]

private def radicandDeriv (e : Sph n) (t : ℝ) (z : Amb n) : Amb n →L[ℝ] ℝ :=
  (2 * height e z) • innerSL ℝ (e : Amb n) +
    (1 - t ^ 2) • (2 • (innerSL ℝ (projCLM e z)).comp (projCLM e))

private theorem hasFDerivAt_radicand (e : Sph n) (t : ℝ) (z : Amb n) :
    HasFDerivAt (radicand e t) (radicandDeriv e t z) z := by
  exact (((innerSL ℝ (e : Amb n)).hasFDerivAt.pow 2).add
    ((projCLM e).hasFDerivAt.norm_sq.const_mul (1 - t ^ 2))).congr_fderiv (by
      ext v
      simp [radicandDeriv, height, mul_assoc])

private def axialDeriv (e : Sph n) (t : ℝ) (z : Amb n) : Amb n →L[ℝ] ℝ :=
  (1 / (2 * Real.sqrt (radicand e t z))) • radicandDeriv e t z -
    t • innerSL ℝ (e : Amb n)

def resizeDeriv (e : Sph n) (t : ℝ) (z : Amb n) : Amb n →L[ℝ] Amb n :=
  t • ContinuousLinearMap.id ℝ _ + (axialDeriv e t z).smulRight (e : Amb n)

theorem hasFDerivAt_resize (e : Sph n) (t : ℝ) (z : Amb n)
    (hz : 0 < radicand e t z) : HasFDerivAt (resize e t) (resizeDeriv e t z) z := by
  have hf := ((hasFDerivAt_radicand e t z).sqrt hz.ne').sub
    ((innerSL ℝ (e : Amb n)).hasFDerivAt.const_mul t)
  have he : resize e t = fun z => t • z +
      (Real.sqrt (radicand e t z) - t * height e z) • (e : Amb n) := by
    funext z
    simp only [resize, spinProj, ← show inner ℝ (e : Amb n) z = height e z from rfl,
      smul_sub, sub_smul, smul_smul]
    abel
  rw [he]
  exact ((hasFDerivAt_id z).const_smul t).add (hf.smul_const (e : Amb n))

theorem det_resizeDeriv (e : Sph n) {t : ℝ} (ht : 0 < t) {z : Amb n}
    (hz : 0 < radicand e t z) :
    (resizeDeriv e t z).det = t ^ (n - 1) * (height e z / height e (resize e t z)) := by
  have ha : axialDeriv e t z (e : Amb n) = height e z / height e (resize e t z) - t := by
    have hp : projCLM e (e : Amb n) = 0 := by simp [projCLM]
    simp [axialDeriv, radicandDeriv, hp, height_resize]
    field_simp [(Real.sqrt_pos.2 hz).ne']
  let l : Amb n →ₗ[ℝ] ℝ := t⁻¹ • (axialDeriv e t z).toLinearMap
  have hd : (resizeDeriv e t z).toLinearMap =
      t • (LinearMap.id + l.smulRight (e : Amb n)) := by
    ext v
    simp [resizeDeriv, l, smul_add, smul_smul, ht.ne']
  rw [ContinuousLinearMap.det, hd, LinearMap.det_smul, det_id_add_rankOne]
  have hn : 0 < n := by
    have : Nontrivial (Amb n) := ⟨⟨(e : Amb n), 0, by exact ne_of_apply_ne norm (by simp)⟩⟩
    simpa using (Module.finrank_pos (R := ℝ) (M := Amb n))
  have hpow : t ^ n = t ^ (n - 1) * t := calc
    _ = t ^ (n - 1 + 1) := congrArg (t ^ ·) (Nat.sub_add_cancel (Nat.succ_le_of_lt hn)).symm
    _ = _ := pow_succ _ _
  rw [show Module.finrank ℝ (Amb n) = n by simp, hpow]
  simp only [l, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, ha]
  field_simp [ht.ne', show height e (resize e t z) ≠ 0 by
    rw [height_resize]; exact (Real.sqrt_pos.2 hz).ne']
  ring

end

end SigmaModel.Bg.ZonalWeighted
