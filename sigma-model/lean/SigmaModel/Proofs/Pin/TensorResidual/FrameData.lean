module

public import SigmaModel.Proofs.Pin.TensorResidual.CubeGeometry
public import SigmaModel.Proofs.Lift.JointDivergence.Transport

/-! Common-frame and parent-frame coordinate bounds, L4407–L4461.
The extra fixed dimension factors fit between the logarithmic windows. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.PinTensorResidual

open Bg LiftFlatScore LiftUncutSmoothProof LiftPushforward
noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

/-- Uniform bounds on either direction of the common-frame change, in the
coordinate sup norm. -/
theorem frame_norms (e : Sph n) (V : Config (Coarse D) n)
    (hV : ∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n)) :
    let R := D.chart.commonFrame e V
    Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
    (∀ z, ‖R *ᵥ z‖ ≤ (n+1:ℝ) * ‖z‖) ∧
    ∀ z, ‖Rᵀ *ᵥ z‖ ≤ (n+1:ℝ) * ‖z‖ := by
  intro R
  have ha (x : Fine D) : -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) :=
    (by norm_num : (-1:ℝ) < 0).trans (hV _)
  have hor := LiftInverseSource.commonFrame_orthogonal D.chart e V ha
  have hR : Rᵀ * R = 1 := by
    convert hor.1 using 1
    ext i j
    simp [Matrix.one_apply]
  refine ⟨hR,mul_eq_one_comm.mp hR, ?_, ?_⟩
  · intro z
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    calc
      _ ≤ ‖siteVector i.1 (R *ᵥ z)‖ := by
        rw [← siteVector_apply i.1 (R *ᵥ z) i.2]
        exact PiLp.norm_apply_le _ _
      _ = ‖siteVector i.1 z‖ := by
        rw [siteVector_frame, (ShortestRotation.proof n e (V (D.chart.parent i.1)) (ha _)).1]
      _ ≤ (n+1:ℝ) * ‖z‖ := by
        exact ((siteVector i.1).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((siteVector_norm _).trans (by linarith)) (norm_nonneg _))
  · intro z
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have ha' : -1 < inner ℝ (V (D.chart.parent i.1) : Amb n) (e : Amb n) := by
      rw [real_inner_comm]
      exact ha _
    change ‖LiftFlat.coordinatesAt (Rᵀ *ᵥ z) i.1 i.2‖ ≤ _
    rw [LiftVelocity.coordinatesAt_frame_transpose D.chart e V]
    exact (PiLp.norm_apply_le _ _).trans
      (((ShortestRotation.proof n _ _ ha').1 _).trans_le
        (LiftFlat.norm_coordinatesAt_le _ _))

/-- Projection onto the parent tangent plane acts sitewise, so it has
dimension-dependent norm independent of the site count. -/
theorem tangent_norm (V : Config (Coarse D) n) (z : D.InputCoord → ℝ) :
    ‖D.chart.tangent V *ᵥ z‖ ≤ (n+1:ℝ) * ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ ≤ ‖siteVector i.1 (D.chart.tangent V *ᵥ z)‖ := by
      rw [← siteVector_apply i.1 (D.chart.tangent V *ᵥ z) i.2]
      exact PiLp.norm_apply_le _ _
    _ ≤ ‖siteVector i.1 z‖ := by
      rw [projection_site]
      exact SpinOutput.project_norm_le _ _
    _ ≤ _ := ((siteVector i.1).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((siteVector_norm _).trans (by linarith)) (norm_nonneg _))

/-- At a point of the small common box the tangent parent coordinates have
norm at most s^52. The readout lies in the clipping plateau. -/
theorem parent_point (hr : ChartReady D) (hns : (n+1:ℝ) ≤ Real.log D.strength)
    (e : Sph n) (p : D.CommonCoords) (hp : p ∈ D.commonBox 50) :
    let V := D.chart.outputAt e p.1
    let z := D.chart.coordinates (D.commonRead e p).1 V
    D.chart.read V z = (D.commonRead e p).1 ∧
    D.chart.tangent V *ᵥ z = z ∧
    ‖z‖ ≤ Real.log D.strength ^ (52:ℝ) ∧
    ∀ x, ‖spinChartProject (pole D.chart V x) z x‖ < scale D.chart ^ 60 := by
  intro V z
  let s := Real.log D.strength
  let R := D.chart.commonFrame e V
  have hV := cube_output D hr e p.1 hp.1
  obtain ⟨hR,hR',hforward,hback⟩ := frame_norms D e V hV.positive
  have hp' : ‖p.2‖ ≤ s^50 := by
    have h := hp.2
    change ‖p.2‖ ≤ s^(50:ℝ) at h
    rwa [show (50:ℝ) = ((50:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  have hraw : ‖R *ᵥ p.2‖ ≤ s^51 := by
    calc
      _ ≤ (n+1:ℝ) * ‖p.2‖ := hforward _
      _ ≤ s * s^50 := mul_le_mul hns hp' (norm_nonneg _) (by positivity [hr.hs])
      _ = _ := by ring
  have hsite (y : D.InputCoord → ℝ) (x : Fine D) :
      ‖spinChartProject (pole D.chart V x) y x‖ ≤ (n+1:ℝ)*‖y‖ :=
    (project_norm_le D.chart V y x).trans (((siteVector x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ((siteVector_norm _).trans (by linarith)) (norm_nonneg _)))
  have hplateau (x : Fine D) :
      ‖spinChartProject (pole D.chart V x) (R *ᵥ p.2) x‖ ≤ s^60 := by
    calc
      _ ≤ (n+1:ℝ)*‖R *ᵥ p.2‖ := hsite _ _
      _ ≤ s*s^51 := mul_le_mul hns hraw (norm_nonneg _) (by positivity [hr.hs])
      _ = s^52 := by ring
      _ ≤ _ := pow_le_pow_right₀ hr.hs (by decide)
  have hz : z = D.chart.tangent V *ᵥ (R *ᵥ p.2) :=
    coordinates_read D.chart V (chart_scale D hr) _ hplateau
  have hnz : ‖z‖ ≤ s^52 := by
    rw [hz]
    calc
      _ ≤ (n+1:ℝ)*‖R *ᵥ p.2‖ := tangent_norm D V _
      _ ≤ s*s^51 := mul_le_mul hns hraw (norm_nonneg _) (by positivity [hr.hs])
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, fun x => ?_⟩
  · rw [hz, read_projected]
    rfl
  · rw [hz, Matrix.mulVec_mulVec, tangent_idem]
  · rw [show (52:ℝ) = ((52:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact hnz
  · have h := hsite z x
    have h' := mul_le_mul hns hnz (norm_nonneg _) (by positivity [hr.hs])
    change _ < s^60
    exact (h.trans (h'.trans_eq (by ring : s*s^52 = s^53))).trans_lt
      (pow_lt_pow_right₀ (by linarith [hr.log_ge]) (by decide))

end
end SigmaModel.PinTensorResidual
