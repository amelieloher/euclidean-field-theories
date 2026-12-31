module

public import SigmaModel.Proofs.Lift.FlatScore.Clip
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-!
# Normalized parent coordinates for the flat score

This rewrites the chart and area arguments of L3866–L3881 in units of the
clipping radius. All the readouts in L3890–L3900 use the same parent rotation.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

open Bg

noncomputable section

variable {n : ℕ}

def siteVector {I : Type*} [Fintype I] (x : I) : (I × Fin n → ℝ) →L[ℝ] Amb n :=
  ∑ j : Fin n, (ContinuousLinearMap.proj (x, j)).smulRight (EuclideanSpace.single j 1)

@[simp] theorem siteVector_apply {I : Type*} [Fintype I] (x : I) (w : I × Fin n → ℝ)
    (j : Fin n) : siteVector x w j = w (x, j) := by
  simp [siteVector, Pi.single_apply]

theorem siteVector_norm {I : Type*} [Fintype I] (x : I) :
    ‖siteVector (n := n) x‖ ≤ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [siteVector, sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin n, ‖w‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa [norm_smul] using (norm_le_pi_norm w (x, j))
    _ = _ := by simp [nsmul_eq_mul]

def projection (e : Sph n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)

@[simp] theorem projection_apply (e : Sph n) (z : Amb n) : projection e z = spinProj e z := by
  simp [projection, spinProj]

theorem projection_norm (e : Sph n) : ‖projection e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [projection_apply, one_mul]
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hsq : ‖spinProj e z‖ ^ 2 = ‖z‖ ^ 2 - inner ℝ (e : Amb n) z ^ 2 := by
    rw [spinProj, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, he, real_inner_comm z (e : Amb n)]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith only [hsq, sq_nonneg (inner ℝ (e : Amb n) z)])

theorem inner_projection (e : Sph n) (z : Amb n) :
    inner ℝ (e : Amb n) (projection e z) = 0 := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  simp [spinProj, inner_sub_right, real_inner_smul_right, he]

def height (t : ℝ) (u : Amb n) : ℝ := Real.sqrt (1 - t ^ 2 * ‖u‖ ^ 2)

def heightCorrection (t : ℝ) (u : Amb n) : ℝ := -‖u‖ ^ 2 / (1 + height t u)

theorem height_eq (t : ℝ) (u : Amb n) (h : 0 ≤ 1 - t ^ 2 * ‖u‖ ^ 2) :
    height t u = 1 + t ^ 2 * heightCorrection t u := by
  have hs : height t u ^ 2 = 1 - t ^ 2 * ‖u‖ ^ 2 := Real.sq_sqrt h
  have hp : 0 < 1 + height t u := by unfold height; positivity
  unfold heightCorrection
  apply (eq_of_sub_eq_zero ?_)
  field_simp [hp.ne']
  nlinarith only [hs]

def graphPoint (e : Sph n) (t : ℝ) (u : Amb n) : Amb n :=
  height t u • (e : Amb n) + t • u

theorem graphPoint_eq_graph (e : Sph n) (t : ℝ) (u : SpinTangent e) :
    graphPoint e t u = spinGraphChart e (t • u) := by
  simp [graphPoint, height, spinGraphChart, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem graphPoint_mem (e : Sph n) {t : ℝ} {u : Amb n}
    (he : inner ℝ (e : Amb n) u = 0) (ht : |t| * ‖u‖ ≤ 1) :
    graphPoint e t u ∈ Metric.sphere (0 : Amb n) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hnorm : ‖(e : Amb n)‖ = 1 := by simp
  have hp : t ^ 2 * ‖u‖ ^ 2 ≤ 1 := by
    simpa only [mul_pow, sq_abs, one_pow] using
      (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ht 2)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [graphPoint, norm_add_sq_real]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnorm, one_pow, mul_one,
    real_inner_smul_left, real_inner_smul_right, he, mul_zero, add_zero, height,
    Real.sq_sqrt (sub_nonneg.mpr hp)]
  ring

theorem graphPoint_inner (e : Sph n) (t : ℝ) {u : Amb n}
    (he : inner ℝ (e : Amb n) u = 0) :
    inner ℝ (e : Amb n) (graphPoint e t u) = height t u := by
  have hn : ‖(e : Amb n)‖ = 1 := by simp
  simp [graphPoint, inner_add_right, real_inner_smul_right, he, hn]

theorem outputAt_eq {X Y : Type} [Fintype Y] (D : LiftChart X Y n) (e : Sph n)
    {R : ℝ} (hR : R ≠ 0) (w : LiftChart.Coord Y n → ℝ) (j : Y)
    (hscale : |spinNoise D.strength * R| *
      ‖R⁻¹ • projection e (siteVector j w)‖ ≤ 1) :
    (D.outputAt e w j : Amb n) =
      graphPoint e (spinNoise D.strength * R) (R⁻¹ • projection e (siteVector j w)) := by
  classical
  let u := spinChartProject e w j
  have hu : (u : Amb n) = projection e (siteVector j w) := by
    rw [projection_apply]
    change spinProj e (WithLp.toLp 2 (fun i => w (j, i))) = _
    congr 1
    ext k
    simp
  have he :
      graphPoint e (spinNoise D.strength * R) (R⁻¹ • projection e (siteVector j w)) =
        spinGraphChart e (spinNoise D.strength • u) := by
    rw [← hu]
    calc
      _ = spinGraphChart e ((spinNoise D.strength * R) • (R⁻¹ • u)) :=
        graphPoint_eq_graph _ _ (R⁻¹ • u)
      _ = _ := by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hR, mul_one]
  have hmem := graphPoint_mem e
    (t := spinNoise D.strength * R) (u := R⁻¹ • projection e (siteVector j w))
    (by rw [real_inner_smul_right, inner_projection, mul_zero]) hscale
  rw [he] at hmem
  rw [he]
  unfold LiftChart.outputAt
  change (↑(if h : spinGraphChart e (spinNoise D.strength • u) ∈ Metric.sphere (0 : Amb n) 1
    then (⟨spinGraphChart e (spinNoise D.strength • u), h⟩ : Sph n) else e) : Amb n) = _
  rw [dite_eq_left hmem]

section Readout

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem siteVector_frame (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (z : LiftChart.Coord X n → ℝ) (x : X) :
    siteVector x (D.commonFrame e V *ᵥ z) =
      shortestRotation e (V (D.parent x)) (siteVector x z) := by
  classical
  have hvec : siteVector x z = ∑ j : Fin n, z (x, j) • EuclideanSpace.single j 1 := by
    simp [siteVector]
  ext i
  rw [siteVector_apply, hvec, map_sum]
  simp [LiftChart.commonFrame, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, spinMatrix,
    mul_comm]

private theorem rotation_projection (e v : Sph n)
    (h : -1 < inner ℝ (e : Amb n) (v : Amb n)) (z : Amb n) :
    projection v (shortestRotation e v z) = shortestRotation e v (projection e z) := by
  let O := shortestRotation (e : Amb n) v
  obtain ⟨hO, he, _⟩ := ShortestRotation.proof n e v h
  have hinner : inner ℝ (v : Amb n) (O z) = inner ℝ (e : Amb n) z := by
    have he' : O e = (v : Amb n) := he
    have hn := congrArg (fun x : ℝ => x ^ 2) (hO (e - z))
    rw [map_sub, he'] at hn
    simp only [norm_sub_sq_real, norm_eq_of_mem_sphere, hO] at hn
    dsimp only [O]
    linarith only [hn]
  change projection v (O z) = O (projection e z)
  simp only [projection_apply, spinProj, hinner, map_sub, map_smul, show O e = (v : Amb n) from he]

omit [Fintype Y] in
/-- The parent tangent, after clipping, is the rotation of the same fixed-frame
clipped coordinate. The rotation does not alter its radius. -/
theorem clip_eq_rotated (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (z : LiftChart.Coord X n → ℝ) (x : X) (hs : 0 < Real.log D.strength)
    (h : -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n)) :
    let R := Real.log D.strength ^ 60
    D.clip V (D.commonFrame e V *ᵥ z) x =
      R • shortestRotation e (V (D.parent x)) (unitClip (R⁻¹ • projection e (siteVector x z))) := by
  intro R
  let v := V (D.parent x)
  let O := shortestRotation (e : Amb n) v
  have hO : ∀ a, ‖O a‖ = ‖a‖ := (ShortestRotation.proof n e v h).1
  have hProj (w : LiftChart.Coord X n → ℝ) :
      (spinChartProject v w x : Amb n) = projection v (siteVector x w) := by
    rw [projection_apply]
    change spinProj v (WithLp.toLp 2 (fun i => w (x, i))) = _
    congr 1
    ext i
    exact (siteVector_apply x w i).symm
  have hP : (spinChartProject v (D.commonFrame e V *ᵥ z) x : Amb n) =
      O (projection e (siteVector x z)) := by
    rw [hProj, siteVector_frame, rotation_projection e v h]
  have hr : (Real.log D.strength ^ 3) ^ 20 = R := by rw [← pow_mul]
  have hr' : 0 < R := pow_pos hs _
  change (spinChartClip (Real.log D.strength ^ 3)
    (spinChartProject v (D.commonFrame e V *ᵥ z) x) : Amb n) = _
  change Bg.descendingCutoff 1 2
    (‖(spinChartProject v (D.commonFrame e V *ᵥ z) x : Amb n)‖ /
      (Real.log D.strength ^ 3) ^ 20) •
      (spinChartProject v (D.commonFrame e V *ᵥ z) x : Amb n) = _
  rw [hr, hP, hO, unitClip_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr'),
    div_eq_inv_mul, map_smul, map_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hr'.ne']

omit [Fintype X] [Fintype Y] in
theorem read_eq_graphPoint (D : LiftChart X Y n) (V : Config Y n)
    (z : LiftChart.Coord X n → ℝ) (x : X)
    (h : |spinNoise D.strength| * ‖D.clip V z x‖ ≤ 1) :
    (D.read V z x : Amb n) =
      graphPoint (V (D.parent x)) (spinNoise D.strength) (D.clip V z x) := by
  classical
  let v := V (D.parent x)
  let c := spinChartClip (Real.log D.strength ^ 3) (spinChartProject v z x)
  have ho : inner ℝ (v : Amb n) (c : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp c.property
  have hm := graphPoint_mem v ho h
  rw [graphPoint_eq_graph v _ c] at hm
  rw [show D.clip V z x = (c : Amb n) from rfl, ← show v = V (D.parent x) from rfl,
    graphPoint_eq_graph]
  change (↑(if h : spinGraphChart v (spinNoise D.strength • c) ∈ Metric.sphere (0 : Amb n) 1
    then (⟨spinGraphChart v (spinNoise D.strength • c), h⟩ : Sph n) else v) : Amb n) = _
  rw [dite_eq_left hm]

end Readout

end

end SigmaModel.LiftFlatScore
