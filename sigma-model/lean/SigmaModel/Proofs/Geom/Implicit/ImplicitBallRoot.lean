module

public import SigmaModel.Statements.Geom.Implicit
public import SigmaModel.Proofs.Exp.FreeGaussian.Series
public import SigmaModel.Proofs.Geom.Implicit.Residual
public import Mathlib.Topology.MetricSpace.Contracting

/-! Proof of ImplicitBallRoot, P2:L1049–1051.
The residual is Lipschitz on the closed coordinate ball by the row bound on
its derivative. The contraction has a unique fixed point strictly inside the ball. -/

public section

open scoped Matrix Matrix.Norms.Operator NNReal

namespace SigmaModel

theorem ImplicitBallRoot.proof : ImplicitBallRoot.Stmt := by
  intro X _ _ r N hr hN A hA hrow F hF hF0 herror
  let S := Metric.closedBall (0 : X → ℝ) r
  let G : (X → ℝ) → X → ℝ := fun z => A⁻¹ *ᵥ (A *ᵥ z - F z)
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hG (z : X → ℝ) : G z = z - A⁻¹ *ᵥ F z := by
    dsimp only [G]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet,
      Matrix.one_mulVec]
  have hNnorm : ‖A⁻¹‖ ≤ N := FreeGaussian.norm_le_rows _ hN.le hrow
  have hdiff (z : X → ℝ) (hz : z ∈ S) : DifferentiableAt ℝ F z := by
    have hzb : z ∈ Metric.ball 0 (2 * r) :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))
    exact (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hzb)).differentiableAt (by simp)
  have hcontr (u v : X → ℝ) (hu : u ∈ S) (hv : v ∈ S) :
      ‖G u - G v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    have he := GeomImplicit.residual_norm_sub_le A F (convex_closedBall 0 r) hdiff
      (by positivity : 0 ≤ 1 / (2 * N)) herror hu hv
    dsimp only [G]
    rw [← Matrix.mulVec_sub]
    calc
      _ ≤ ‖A⁻¹‖ * ‖(A *ᵥ u - F u) - (A *ᵥ v - F v)‖ :=
        Matrix.linfty_opNorm_mulVec _ _
      _ ≤ N * (1 / (2 * N) * ‖u - v‖) :=
        mul_le_mul hNnorm he (norm_nonneg _) hN.le
      _ = _ := by field_simp
  have hG0 : ‖G 0‖ ≤ N * ‖F 0‖ := by
    rw [hG, zero_sub, norm_neg]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right hNnorm (norm_nonneg _))
  have hsmall : N * ‖F 0‖ ≤ r / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * N by positivity)).mp hF0
    linarith
  have hzero : 0 ∈ S := Metric.mem_closedBall_self hr.le
  have hmaps : Set.MapsTo G S S := by
    intro z hz
    have hz' : ‖z‖ ≤ r := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right] using hz
    have h := hcontr z 0 hz hzero
    rw [sub_zero] at h
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    calc
      ‖G z‖ = ‖G z - G 0 + G 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖G z - G 0‖ + ‖G 0‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict G S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    simpa only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hcontr u.val v.val u.property v.property
  obtain ⟨z, hz, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hc hzero
      (edist_ne_top _ _)
  have hfix' : G z = z := hfix
  have hroot : F z = 0 := by
    rw [hG] at hfix'
    have hvanish : A⁻¹ *ᵥ F z = 0 := by
      exact sub_eq_self.mp hfix'
    have he := congrArg (fun v => A *ᵥ v) hvanish
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at he
    exact he
  have hsize : ‖z‖ ≤ 2 * N * ‖F 0‖ := by
    have h := hcontr z 0 hz hzero
    rw [hfix', sub_zero] at h
    have ht := norm_add_le (z - G 0) (G 0)
    rw [sub_add_cancel] at ht
    linarith
  refine ⟨z, Metric.mem_ball.mpr ?_, hroot, hsize, ?_⟩
  · rw [dist_zero_right]
    linarith
  · intro w hw hwroot
    have hwfix : G w = w := by rw [hG, hwroot, Matrix.mulVec_zero, sub_zero]
    have h := hcontr w z hw hz
    rw [hwfix, hfix'] at h
    have hnorm : ‖w - z‖ = 0 := by linarith [norm_nonneg (w - z)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end SigmaModel

