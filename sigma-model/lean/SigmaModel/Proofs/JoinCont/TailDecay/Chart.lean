module

public import SigmaModel.Defs.JoinCont.Cut
public import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-! # Reciprocal coordinates for `JoinContTailDecay` (P2:L4131–4135)

Cancel the dilation parameter from the denominator of the reciprocal coordinate.
The resulting ambient formula also applies at the north pole.
-/

@[expose] public section

open scoped InnerProductSpace

namespace SigmaModel.JoinContTailDecay

noncomputable section

/-- The reflection used in the reciprocal stereographic chart. -/
def conjIso : E2 →ₗᵢ[ℝ] E2 where
  toFun := joinConj
  map_add' u v := by
    ext i
    fin_cases i <;> simp [joinConj, add_comm]
  map_smul' a u := by
    ext i
    fin_cases i <;> simp [joinConj]
  norm_map' u := by
    have he : ‖joinConj u‖ ^ 2 = ‖u‖ ^ 2 := by
      simp [joinConj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 he

/-- The ambient reciprocal formula with the overall factor of dilation removed. -/
def reciprocalCore (p : E2 × Amb 3) : E2 :=
  (halfSpaceMobiusDenom p.1 0 p.2)⁻¹ •
    conjIso (WithLp.toLp 2 ![p.2 0, p.2 1] - (1 - p.2 2) • p.1)

/-- Away from north, the homogeneous denominator is the squared finite-chart distance
times the chart's homogeneous coordinate. -/
theorem denom_zero_eq {w : Amb 3} (hw : ‖w‖ = 1) (hs : w 2 ≠ 1) (y : E2) :
    halfSpaceMobiusDenom y 0 w = (1 - w 2) * ‖joinStereo w - y‖ ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq w
  rw [hw, Fin.sum_univ_three] at h
  have hσ : 1 - w 2 ≠ 0 := sub_ne_zero.mpr hs.symm
  simp only [halfSpaceMobiusDenom, joinStereo, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  field_simp
  linear_combination h

/-- The reciprocal coordinate after the half-space action is linear in its scale. -/
theorem reciprocal_mobius_eq (y : E2) (η : ℝ) (w : Amb 3)
    (h : 0 < halfSpaceMobiusDenom y 0 w) (hs : w 2 ≤ 1) :
    0 < 1 + halfSpaceMobius y η w 2 ∧
      joinReciprocal (halfSpaceMobius y η w) = η • reciprocalCore (y, w) := by
  set d := halfSpaceMobiusDenom y 0 w with hd
  set dη := halfSpaceMobiusDenom y η w with hdη
  have he : dη = d + η ^ 2 * (1 - w 2) := by
    simp only [hdη, hd, halfSpaceMobiusDenom]
    ring
  have hη : 0 < dη := by
    rw [he]
    exact add_pos_of_pos_of_nonneg h (mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hs))
  have htwo : 1 + halfSpaceMobius y η w 2 = 2 * d / dη := by
    change 1 + (dη - 2 * η ^ 2 * (1 - w 2)) / dη = _
    field_simp
    linarith
  refine ⟨htwo.symm ▸ (by positivity : 0 < 2 * d / dη), ?_⟩
  rw [joinReciprocal, htwo]
  ext i
  fin_cases i <;>
    simp [reciprocalCore, conjIso, joinConj, halfSpaceMobius, ← hd, ← hdη] <;>
    field_simp
  all_goals ring

/-- In the finite chart the ambient formula is reflected Euclidean inversion. -/
theorem reciprocalCore_eq_inversion {w : Amb 3} (hw : ‖w‖ = 1) (hs : w 2 ≠ 1)
    (y : E2) (hy : joinStereo w ≠ y) :
    reciprocalCore (y, w) = conjIso (EuclideanGeometry.inversion 0 1 (joinStereo w - y)) := by
  have hσ : 1 - w 2 ≠ 0 := sub_ne_zero.mpr hs.symm
  have hu : ‖joinStereo w - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  have hvec : WithLp.toLp 2 ![w 0, w 1] - (1 - w 2) • y =
      (1 - w 2) • (joinStereo w - y) := by
    rw [joinStereo, smul_sub, smul_smul, mul_inv_cancel₀ hσ, one_smul]
  rw [reciprocalCore, denom_zero_eq hw hs, hvec, EuclideanGeometry.inversion]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    dist_zero_right, one_div, LinearIsometry.map_smul, smul_smul]
  congr 1
  field_simp

private theorem contDiff_horizontal :
    ContDiff ℝ 1 (fun w : Amb 3 => (WithLp.toLp 2 ![w 0, w 1] : E2)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_euclidean.mp contDiff_id) 0
  · exact (contDiff_euclidean.mp contDiff_id) 1

/-- The homogeneous half-space denominator is jointly continuously differentiable. -/
theorem contDiff_denom_zero :
    ContDiff ℝ 1 (fun p : E2 × Amb 3 => halfSpaceMobiusDenom p.1 0 p.2) := by
  have hs : ContDiff ℝ 1 (fun p : E2 × Amb 3 => 1 - p.2 2) :=
    contDiff_const.sub ((contDiff_euclidean.mp contDiff_snd) (2 : Fin 3))
  exact ((contDiff_const.sub hs).sub
    (contDiff_const.mul ((contDiff_horizontal.comp contDiff_snd).inner ℝ contDiff_fst))).add
    (((contDiff_fst.norm_sq ℝ).add contDiff_const).mul hs)

/-- The reciprocal formula is continuously differentiable even at the north pole. -/
theorem contDiffOn_reciprocalCore :
    ContDiffOn ℝ 1 reciprocalCore {p | 0 < halfSpaceMobiusDenom p.1 0 p.2} := by
  intro p hp
  have hs : ContDiff ℝ 1 (fun p : E2 × Amb 3 => 1 - p.2 2) :=
    contDiff_const.sub ((contDiff_euclidean.mp contDiff_snd) (2 : Fin 3))
  have hvec := (contDiff_horizontal.comp contDiff_snd).sub (hs.smul contDiff_fst)
  exact ((contDiff_denom_zero.contDiffAt.inv (ne_of_gt hp)).smul
    (conjIso.toContinuousLinearMap.contDiff.comp hvec).contDiffAt).contDiffWithinAt

/-- The homogeneous denominator at the north pole is independent of the translation. -/
theorem denom_zero_north (y : E2) : halfSpaceMobiusDenom y 0 joinNorth = 2 := by
  have h0 : (WithLp.toLp 2 ![joinNorth 0, joinNorth 1] : E2) = 0 := by
    ext i
    fin_cases i <;> simp [joinNorth]
  have h2 : joinNorth 2 = 1 := by simp [joinNorth]
  norm_num [halfSpaceMobiusDenom, h0, h2]

/-- The value and derivative bounds for the reflected reciprocal of a nonzero chart. -/
theorem reflectedInversion_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E2} {x : E} (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    ‖conjIso (EuclideanGeometry.inversion 0 1 (g x))‖ = ‖g x‖⁻¹ ∧
      ‖fderiv ℝ (fun z => conjIso (EuclideanGeometry.inversion 0 1 (g z))) x‖ ≤
        (‖g x‖ ^ 2)⁻¹ * ‖fderiv ℝ g x‖ := by
  constructor
  · simpa [one_div] using EuclideanGeometry.dist_inversion_center (0 : E2) (g x) 1
  · have hI := EuclideanGeometry.hasFDerivAt_inversion (R := 1) hx
    have h := conjIso.toContinuousLinearMap.hasFDerivAt.comp x (hI.comp x hg.hasFDerivAt)
    change ‖fderiv ℝ (conjIso.toContinuousLinearMap ∘ EuclideanGeometry.inversion 0 1 ∘ g) x‖ ≤ _
    rw [h.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map, smul_apply, norm_smul,
      dist_zero_right, one_div, Real.norm_eq_abs, abs_pow, abs_inv, abs_norm, inv_pow]
    have href : ‖(ℝ ∙ (g x - 0))ᗮ.reflection (fderiv ℝ g x u)‖ = ‖fderiv ℝ g x u‖ :=
      LinearIsometryEquiv.norm_map _ _
    change (‖g x‖ ^ 2)⁻¹ * ‖(ℝ ∙ (g x - 0))ᗮ.reflection (fderiv ℝ g x u)‖ ≤ _
    rw [href, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm u) (inv_nonneg.mpr (sq_nonneg _))

end
end SigmaModel.JoinContTailDecay
