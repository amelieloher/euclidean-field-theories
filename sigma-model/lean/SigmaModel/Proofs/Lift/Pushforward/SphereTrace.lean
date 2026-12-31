module

public import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
public import SigmaModel.Proofs.Spin.Output.Graph

/-! The trace of a horizontal field in a sphere graph chart, L4050. -/

public section

open scoped RealInnerProductSpace
open ContinuousLinearMap
namespace SigmaModel.LiftPushforward

open Bg

noncomputable section

variable {n : ℕ}

/-- Projection onto the tangent plane, with ambient target. -/
@[expose] def ambientProj (e : Sph n) : Amb n →L[ℝ] Amb n :=
  (SpinTangent e).subtypeL.comp (SpinOutput.project e)

theorem ambientProj_apply (e : Sph n) (v : Amb n) :
    ambientProj e v = spinProj e v := SpinOutput.project_coe e v

theorem ambientProj_inner (e : Sph n) (v : Amb n) :
    inner ℝ (e : Amb n) (ambientProj e v) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (SpinOutput.project e v).property

theorem ambientProj_eq_self (e : Sph n) {v : Amb n}
    (h : inner ℝ (e : Amb n) v = 0) : ambientProj e v = v := by
  simp [ambientProj_apply, spinProj, h]

theorem ambientProj_idem (e : Sph n) (v : Amb n) :
    ambientProj e (ambientProj e v) = ambientProj e v :=
  ambientProj_eq_self e (ambientProj_inner e v)

theorem ambientProj_pole (e : Sph n) : ambientProj e (e : Amb n) = 0 := by
  simp [ambientProj_apply, spinProj]

theorem ambientProj_symm (e : Sph n) (u v : Amb n) :
    inner ℝ (ambientProj e u) v = inner ℝ u (ambientProj e v) := by
  simp only [ambientProj_apply, spinProj, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (e : Amb n) u, real_inner_comm u (e : Amb n), mul_comm]

/-- Lift a tangent vector at the pole to the tangent plane at the graph point.
The factor of the chart scale is supplied when this map is applied. -/
@[expose] def horizontal (e q : Sph n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ _ -
    (inner ℝ (e : Amb n) (q : Amb n))⁻¹ •
      (innerSL ℝ (q : Amb n)).smulRight (e : Amb n)

theorem horizontal_apply (e q : Sph n) (v : Amb n) :
    horizontal e q v = v - (inner ℝ (q : Amb n) v / inner ℝ (e : Amb n) (q : Amb n)) •
      (e : Amb n) := by
  simp [horizontal, div_eq_inv_mul, smul_smul]

theorem horizontal_tangent (e q : Sph n) (h : inner ℝ (e : Amb n) (q : Amb n) ≠ 0)
    (v : Amb n) : inner ℝ (q : Amb n) (horizontal e q v) = 0 := by
  rw [horizontal_apply, inner_sub_right, real_inner_smul_right, real_inner_comm (q : Amb n) e]
  rw [div_mul_cancel₀ _ (by rwa [real_inner_comm]) , sub_self]

theorem proj_horizontal (e q : Sph n) {v : Amb n}
    (hv : inner ℝ (e : Amb n) v = 0) : ambientProj e (horizontal e q v) = v := by
  rw [horizontal_apply, map_sub, map_smul, ambientProj_pole, smul_zero, sub_zero,
    ambientProj_eq_self e hv]

/-- Pairing a horizontal rotation coefficient with its generator yields the
horizontal velocity, by the rotation frame identity. -/
theorem horizontal_reconstruct (q : Sph n) (v : Amb n)
    (hv : inner ℝ (q : Amb n) v = 0) :
    ∑ a : RotPlane n, inner ℝ (planeGenerator a q) v • planeGenerator a q = v := by
  rw [(SphereCalculus.proof.{0} n q).1 v, spinProj, hv, zero_smul, sub_zero]

private theorem coordinate_sum (v : Amb n) :
    ∑ j : Fin n, v j • (EuclideanSpace.single j 1 : Amb n) = v := by
  ext j
  simp [Pi.single_apply]

private theorem frame_contract (e q : Sph n)
    (h : inner ℝ (e : Amb n) (q : Amb n) ≠ 0) (M : Amb n →L[ℝ] Amb n)
    (hM : ∀ v, inner ℝ (e : Amb n) (M v) = 0) :
    (∑ a : RotPlane n, inner ℝ (planeGenerator a q)
      (horizontal e q (M (ambientProj e (planeGenerator a q))))) =
      ∑ j : Fin n, M (EuclideanSpace.single j 1) j := by
  calc
    _ = ∑ a : RotPlane n, ∑ j : Fin n,
        (ambientProj e (planeGenerator a q)) j *
          inner ℝ (planeGenerator a q) (horizontal e q (M (EuclideanSpace.single j 1))) := by
      apply Finset.sum_congr rfl
      intro a _
      conv_lhs => rw [← coordinate_sum (ambientProj e (planeGenerator a q))]
      simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      let v := horizontal e q (M (EuclideanSpace.single j 1))
      change ∑ a : RotPlane n, (ambientProj e (planeGenerator a q)) j *
        inner ℝ (planeGenerator a q) v = _
      have he := congrArg (fun w : Amb n => w j) (congrArg (ambientProj e)
        (horizontal_reconstruct q v (horizontal_tangent e q h _)))
      simp only [map_sum, map_smul] at he
      rw [proj_horizontal e q (hM _)] at he
      simpa [v, mul_comm] using he

/-- The derivative of a rotation coefficient of the horizontal field along its rotation.
The height is the positive graph height at the pole. -/
theorem horizontal_coeff_hasDerivAt (e q : Sph n)
    (a : RotPlane n) (v d : Amb n) {γ η : ℝ → Amb n}
    (h : inner ℝ (e : Amb n) (q : Amb n) ≠ 0)
    (hγ : γ 0 = q) (hη : η 0 = v)
    (hγ' : HasDerivAt γ (planeGenerator a q) 0) (hη' : HasDerivAt η d 0) :
    let R := planeGenerator a
    let u := horizontal e q v
    HasDerivAt (fun t =>
      inner ℝ (R (γ t)) (η t - (inner ℝ (γ t) (η t) / inner ℝ (e : Amb n) (γ t)) •
        (e : Amb n)))
      (inner ℝ (R (R q)) u + inner ℝ (R q) (horizontal e q d) -
        inner ℝ (R q) u / inner ℝ (e : Amb n) (q : Amb n) *
          inner ℝ (R q) (e : Amb n)) 0 := by
  let R := planeGenerator a
  let Ht := inner ℝ (e : Amb n) (q : Amb n)
  have hh := (hasDerivAt_const (0 : ℝ) (e : Amb n)).inner ℝ hγ'
  have hn := hγ'.inner ℝ hη'
  simp only [hγ, hη, inner_zero_left, add_zero] at hh hn
  have hd := hn.div hh (by simpa [hγ] using h)
  have hu := hη'.sub (hd.smul (hasDerivAt_const (0 : ℝ) (e : Amb n)))
  have hd' := (R.hasFDerivAt.comp_hasDerivAt 0 hγ').inner ℝ hu
  convert hd' using 1
  · funext t
    simp [R, inner_sub_right, real_inner_smul_right]
  · have hx : (((fun t => inner ℝ (γ t) (η t)) /
        (fun t => inner ℝ (e : Amb n) (γ t))) •
          (fun _ : ℝ => (e : Amb n))) 0 =
        (inner ℝ (γ 0) (η 0) / inner ℝ (e : Amb n) (γ 0)) • (e : Amb n) := rfl
    simp only [Function.comp_apply, Pi.sub_apply, hx, Pi.div_apply, hγ, hη,
      smul_zero, zero_add, horizontal_apply, inner_sub_right, real_inner_smul_right]
    dsimp only [R]
    rw [real_inner_comm (e : Amb n) (planeGenerator a q)]
    field_simp
    ring

/-- Summing the rotation slopes gives the Euclidean trace and the logarithmic
area correction of the graph chart. -/
theorem horizontal_slope_sum (e q : Sph n) (g : ℝ) (v : Amb n)
    (hv : inner ℝ (e : Amb n) v = 0)
    (h : inner ℝ (e : Amb n) (q : Amb n) ≠ 0)
    (M : Amb n →L[ℝ] Amb n) (hM : ∀ b, inner ℝ (e : Amb n) (M b) = 0) :
    let u := horizontal e q v
    (∑ a : RotPlane n, (inner ℝ (planeGenerator a (planeGenerator a q)) u +
      inner ℝ (planeGenerator a q)
        (horizontal e q (g⁻¹ • M (ambientProj e (planeGenerator a q)))) -
      inner ℝ (planeGenerator a q) u / inner ℝ (e : Amb n) (q : Amb n) *
        inner ℝ (planeGenerator a q) (e : Amb n))) =
      g⁻¹ * (∑ j : Fin n, M (EuclideanSpace.single j 1) j) +
        inner ℝ (q : Amb n) v / inner ℝ (e : Amb n) (q : Amb n) ^ 2 := by
  let u := horizontal e q v
  have hu := horizontal_tangent e q h v
  change (∑ a : RotPlane n, (inner ℝ (planeGenerator a (planeGenerator a q)) u +
      inner ℝ (planeGenerator a q)
        (horizontal e q (g⁻¹ • M (ambientProj e (planeGenerator a q)))) -
      inner ℝ (planeGenerator a q) u / inner ℝ (e : Amb n) (q : Amb n) *
        inner ℝ (planeGenerator a q) (e : Amb n))) = _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← sum_inner,
    Harmonics.sum_plane_squares, real_inner_smul_left, hu, mul_zero, zero_add]
  simp_rw [map_smul, real_inner_smul_right, ← Finset.mul_sum, frame_contract e q h M hM]
  have he : (∑ a : RotPlane n, inner ℝ (planeGenerator a q) u /
      inner ℝ (e : Amb n) (q : Amb n) * inner ℝ (planeGenerator a q) (e : Amb n)) =
      inner ℝ u (e : Amb n) / inner ℝ (e : Amb n) (q : Amb n) := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← real_inner_smul_left, ← sum_inner]
    rw [horizontal_reconstruct q u hu]
  rw [he, show u = horizontal e q v from rfl, horizontal_apply, inner_sub_left,
    real_inner_smul_left, real_inner_comm (e : Amb n) v, hv]
  simp only [real_inner_self_eq_norm_sq, show ‖(e : Amb n)‖ = 1 from by simp,
    one_pow, mul_one]
  field_simp
  ring

end
end SigmaModel.LiftPushforward
