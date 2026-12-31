module

public import SigmaModel.Proofs.Del.SampleJoin.AffineGradient
public import SigmaModel.Proofs.Del.SampleJoin.Blend

/-!
# Gradient of the endpoint interpolation for DelSampleJoin

Combine the common affine stencil with the chord estimate under normalization.
This bounds the gradient term of the local energy increment at P2:L4495–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

variable {R : ℕ} [NeZero R]

private theorem GradientEdge.smooth_error {h : ℝ} {o : Site R R} {z : E2} {a : Fin 2}
    (e : GradientEdge h o z a) (hh : 0 < h) {v : JoinContField} {rad B : ℝ} (hB : 0 ≤ B)
    (hv : JoinContRegular rad v) (hv' : DerivativeBound rad B v)
    (hball : Metric.closedBall z (3 * h) ⊆ joinContRegion rad) :
    ‖h⁻¹ • (v (nodePoint h o e.y) - v (nodePoint h o e.x)) -
      fderiv ℝ v z (EuclideanSpace.single a 1)‖ ≤ 3 * B * h := by
  let x := nodePoint h o e.x
  let y := nodePoint h o e.y
  let K := fderiv ℝ v z
  let f : E2 → Amb 3 := fun w => v w - K w
  have hx : x ∈ Metric.closedBall z (3 * h) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact e.near_left.trans (by linarith)
  have hy : y ∈ Metric.closedBall z (3 * h) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact e.near_right
  have hz : z ∈ Metric.closedBall z (3 * h) := Metric.mem_closedBall_self (by positivity)
  have hdv (w : E2) (hw : w ∈ joinContRegion rad) : DifferentiableAt ℝ v w :=
    ((hv.1 w hw).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
  have hd (w : E2) (hw : w ∈ Metric.closedBall z (3 * h)) : DifferentiableAt ℝ f w :=
    (hdv w (hball hw)).sub K.differentiableAt
  have hD (w : E2) (hw : w ∈ Metric.closedBall z (3 * h)) :
      ‖fderiv ℝ f w‖ ≤ 3 * B * h := by
    rw [show f = v - K by rfl, fderiv_sub (hdv w (hball hw)) K.differentiableAt,
      ContinuousLinearMap.fderiv]
    exact (hv'.2 w (hball hw) z (hball hz)).trans (by
      have hw' : ‖w - z‖ ≤ 3 * h := Metric.mem_closedBall.mp hw
      nlinarith only [mul_le_mul_of_nonneg_left hw' hB])
  have hm := (convex_closedBall z (3 * h)).norm_image_sub_le_of_norm_fderiv_le hd hD hx hy
  have hlen : ‖y - x‖ = h := by
    change ‖nodePoint h o e.y - nodePoint h o e.x‖ = h
    rw [e.displacement, norm_smul, Real.norm_of_nonneg hh.le,
      show ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 by simp, mul_one]
  have hiden : f y - f x = (v y - v x) - h • K (EuclideanSpace.single a 1) := by
    have hk : K y - K x = h • K (EuclideanSpace.single a 1) := by
      rw [← map_sub]
      exact (congrArg K e.displacement).trans (K.map_smul h _)
    change (v y - K y) - (v x - K x) = _
    rw [← hk]
    abel
  rw [hlen, hiden] at hm
  have heq : h⁻¹ • (v y - v x) - K (EuclideanSpace.single a 1) =
      h⁻¹ • ((v y - v x) - h • K (EuclideanSpace.single a 1)) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  change ‖h⁻¹ • (v y - v x) - K (EuclideanSpace.single a 1)‖ ≤ _
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  exact (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hh.le)).trans_eq (by field_simp)

theorem GradientEdge.blend_error {h : ℝ} {o : Site R R} {z : E2} {a : Fin 2}
    (e : GradientEdge h o z a) (hh : 0 < h) {v : JoinContField} {rad B η lip : ℝ}
    (hB : 0 ≤ B) (hη : η ≤ 1 / 2) (hlip : 0 ≤ lip) (b : Blend (Site R R) 3)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hv : JoinContRegular rad v) (hv' : DerivativeBound rad B v)
    (hball : Metric.closedBall z (3 * h) ⊆ joinContRegion rad)
    (hx : b.template e.x = v (nodePoint h o e.x))
    (hy : b.template e.y = v (nodePoint h o e.y))
    (hprox₁ : ‖b.template e.x - b.start e.x‖ ≤ η)
    (hprox₂ : ‖b.template e.y - b.start e.y‖ ≤ η)
    (hweight : |b.weight e.y - b.weight e.x| ≤ lip * h) :
    let d := EuclideanSpace.single a (1 : ℝ)
    let dq := fderiv ℝ (Del.affineField h o b.start) z d
    ‖fderiv ℝ (Del.affineField h o (b.path t)) z d - dq‖ ≤
      20 * (‖fderiv ℝ v z d - dq‖ + 3 * B * h + lip * η + η * ‖dq‖) := by
  let d := EuclideanSpace.single a (1 : ℝ)
  let dq := fderiv ℝ (Del.affineField h o b.start) z d
  let du := fderiv ℝ v z d
  let x := e.x
  let y := e.y
  let dx := b.template x - b.start x
  let dy := b.template y - b.start y
  have hη₀ := (norm_nonneg _).trans hprox₁
  have hw (u : Site R R) : 0 ≤ t * b.weight u ∧ t * b.weight u ≤ 1 := by
    exact ⟨mul_nonneg ht.1 (b.weight_mem u).1,
      (mul_le_mul ht.2 (b.weight_mem u).2 (b.weight_mem u).1 zero_le_one).trans_eq (one_mul _)⟩
  have hδ (u : Site R R) (hu : ‖b.template u - b.start u‖ ≤ η) :
      ‖b.perturbation t u‖ ≤ η := by
    rw [Blend.perturbation, norm_smul, Real.norm_of_nonneg (hw u).1]
    exact (mul_le_mul (hw u).2 hu (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hread : h⁻¹ • (dy - dx) = h⁻¹ •
      (v (nodePoint h o y) - v (nodePoint h o x)) - dq := by
    rw [show dq = h⁻¹ • ((b.start y : Amb 3) - b.start x) from e.read b.start]
    change h⁻¹ • ((b.template y - b.start y) - (b.template x - b.start x)) = _
    rw [hx, hy, ← smul_sub]
    congr 1
    abel
  have hdyx : ‖h⁻¹ • (dy - dx)‖ ≤ ‖du - dq‖ + 3 * B * h := by
    rw [hread]
    calc
      _ ≤ ‖h⁻¹ • (v (nodePoint h o y) - v (nodePoint h o x)) - du‖ + ‖du - dq‖ := by
        simp only [← dist_eq_norm]
        exact dist_triangle _ _ _
      _ ≤ _ := by linarith [e.smooth_error hh hB hv hv' hball]
  have hdpert :
      ‖h⁻¹ • (b.perturbation t y - b.perturbation t x)‖ ≤
        ‖du - dq‖ + 3 * B * h + lip * η := by
    have hp : h⁻¹ • (b.perturbation t y - b.perturbation t x) =
        (t * b.weight y) • (h⁻¹ • (dy - dx)) +
          (t * (b.weight y - b.weight x)) • (h⁻¹ • dx) := by
      simp only [Blend.perturbation, dx, dy, smul_sub, smul_smul, mul_sub]
      module
    rw [hp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hw y).1]
      exact ((mul_le_mul_of_nonneg_right (hw y).2 (norm_nonneg _)).trans_eq (one_mul _)).trans hdyx
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
        abs_mul, abs_of_nonneg ht.1]
      have hw' := mul_le_mul ht.2 hweight (abs_nonneg _) zero_le_one
      have hd' : h⁻¹ * ‖dx‖ ≤ h⁻¹ * η :=
        mul_le_mul_of_nonneg_left (show ‖dx‖ ≤ η from hprox₁) (inv_nonneg.mpr hh.le)
      exact (mul_le_mul hw' hd' (mul_nonneg (inv_nonneg.mpr hh.le) (norm_nonneg _))
        (by positivity)).trans_eq (by field_simp)
  change ‖fderiv ℝ (Del.affineField h o (b.path t)) z d - dq‖ ≤ _
  rw [e.read (b.path t), show dq = h⁻¹ • ((b.start y : Amb 3) - b.start x) from e.read b.start]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hc := b.path_chord_difference ht (x := y) (y := x) hη (hδ y hprox₂) (hδ x hprox₁)
  have hg : ‖h⁻¹ • ((b.start y : Amb 3) - b.start x)‖ = ‖dq‖ :=
    congrArg norm (e.read b.start).symm
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)] at hg hdpert
  refine (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hh.le)).trans ?_
  change _ ≤ 20 * (‖du - dq‖ + 3 * B * h + lip * η + η * ‖dq‖)
  calc
    _ = 20 * (h⁻¹ * ‖b.perturbation t y - b.perturbation t x‖ +
        η * (h⁻¹ * ‖(b.start y : Amb 3) - b.start x‖)) := by ring
    _ ≤ _ := by rw [hg]; linarith only [hdpert]

end SigmaModel.DelSampleJoin
