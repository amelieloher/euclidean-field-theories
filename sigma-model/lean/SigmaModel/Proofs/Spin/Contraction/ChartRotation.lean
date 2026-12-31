module

public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
public import SigmaModel.Proofs.Drift.PlaneMap.GaussianSymmetry
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-!
# Orthogonal invariance of the chart for SpinCentredContraction

L3295–L3302 and L3450. Sitewise orthogonal transformations preserve the
centered Gaussian, intertwine the graph readout, and preserve all
quadratic expressions in the ambient coordinates.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] def asVector {X : Type} {n : ℕ} (z : X × Fin n → ℝ) (x : X) : Amb n :=
  WithLp.toLp 2 fun j => z (x, j)

@[expose] def rotateSample {X : Type} {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (z : X × Fin n → ℝ) (p : X × Fin n) : ℝ :=
  R (asVector z p.1) p.2

theorem rotateSample_continuous {X : Type} [Fintype X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) : Continuous (rotateSample (X := X) R) := by
  refine continuous_pi fun p => (EuclideanSpace.proj p.2).continuous.comp
    (R.continuous.comp ?_)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (p.1, i))

private theorem vector_rotateSample {X : Type} {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (z : X × Fin n → ℝ) (x : X) : asVector (rotateSample R z) x = R (asVector z x) := rfl

theorem gaussian_rotateSample {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (C : Matrix X X ℝ) (R : Amb n ≃ₗᵢ[ℝ] Amb n) :
    (Bg.gaussianCoords 0 (spinCovCoords n C)).map (rotateSample R) =
      Bg.gaussianCoords 0 (spinCovCoords n C) := by
  exact DriftPlaneMap.gaussian_map_site_rotation C (Equiv.refl X) R (fun _ _ => rfl)

theorem gaussian_rotateSample_mean {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (C : Matrix X X ℝ) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (m : X × Fin n → ℝ) :
    (Bg.gaussianCoords m (spinCovCoords n C)).map (rotateSample R) =
      Bg.gaussianCoords (rotateSample R m) (spinCovCoords n C) := by
  calc
    _ = (Bg.gaussianCoords 0 (spinCovCoords n C)).map
        (rotateSample R ∘ fun z => m + z) := by
          rw [← Bg.Homotopy.gaussian_coords_translate m,
            Measure.map_map (rotateSample_continuous R).measurable (by fun_prop)]
    _ = (Bg.gaussianCoords 0 (spinCovCoords n C)).map
        ((fun z => rotateSample R m + z) ∘ rotateSample R) := by
          congr 1
          funext z p
          change rotateSample R (m + z) p = _
          unfold rotateSample asVector
          rw [show (WithLp.toLp 2 (fun j => (m + z) (p.1, j)) : Amb n) =
            (WithLp.toLp 2 fun j => m (p.1, j)) + WithLp.toLp 2 (fun j => z (p.1, j))
              from rfl, map_add]
          rfl
    _ = _ := by
      rw [← Measure.map_map (by fun_prop) (rotateSample_continuous R).measurable,
        gaussian_rotateSample, Bg.Homotopy.gaussian_coords_translate]

theorem clipped_rotate {X : Type} {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (e : Amb n) (σ : ℝ) (z : X × Fin n → ℝ) (x : X) :
    ambientClipped σ (R e, rotateSample R z) x = R (ambientClipped σ (e, z) x) := by
  change radialClip (σ ^ 20) (Bg.spinProj (R e) (asVector (rotateSample R z) x)) =
    R (radialClip (σ ^ 20) (Bg.spinProj e (asVector z x)))
  rw [vector_rotateSample]
  simp only [Bg.spinProj, R.inner_map_map, ← map_smul R, ← map_sub R]
  unfold radialClip
  rw [R.norm_map, map_smul]

/-- The clipped graph reads rotations as common spin rotations. -/
theorem chart_readout_rotate {X : Type} {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n)
    {g σ : ℝ} (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) < 1) (z : X × Fin n → ℝ) :
    spinChartReadAmbient (rotSpin R e) g σ (rotateSample R z) =
      rotConfig R (spinChartReadAmbient e g σ z) := by
  have he := ambientChartReadout_agrees e hσ hg z
  have he' := ambientChartReadout_agrees (rotSpin R e) hσ hg (rotateSample R z)
  funext x
  apply Subtype.ext
  change Bg.ambientConfig (spinChartReadAmbient (rotSpin R e) g σ (rotateSample R z)) x =
    R (Bg.ambientConfig (spinChartReadAmbient e g σ z) x)
  rw [← he', ← he]
  change ambientChartReadout g σ (R e, rotateSample R z) x =
    R (ambientChartReadout g σ ((e : Amb n), z) x)
  simp only [ambientChartReadout, clipped_rotate, ← map_smul R, R.norm_map, map_add]

private theorem spinChartQuadratic_inner {X : Type} [Fintype X] {n : ℕ}
    (C : Matrix X X ℝ) (q z : X × Fin n → ℝ) :
    spinChartQuadratic (spinCovCoords n C) q z =
      (∑ x, ∑ y, C x y * inner ℝ (asVector z x) (asVector z y)) / 2 -
        ∑ x, inner ℝ (asVector z x) (asVector q x) := by
  unfold spinChartQuadratic
  simp only [Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real, asVector]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [spinCovCoords, mul_ite, ite_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The scalar quadratic form is invariant with both arguments rotated. -/
theorem spinChartQuadratic_rotate {X : Type} [Fintype X] {n : ℕ}
    (C : Matrix X X ℝ) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q z : X × Fin n → ℝ) :
    spinChartQuadratic (spinCovCoords n C) (rotateSample R q) (rotateSample R z) =
      spinChartQuadratic (spinCovCoords n C) q z := by
  simp only [spinChartQuadratic_inner, vector_rotateSample, R.inner_map_map]

end SigmaModel.SpinContraction
