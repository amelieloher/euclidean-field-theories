module

public import SigmaModel.Proofs.Lift.Uncut.Bounds
public import SigmaModel.Proofs.Lift.InverseSource.ChartParameter
public import SigmaModel.Proofs.Pin.TensorResidual.ChartGeometry

/-! Output-chart normal translations. In L4407–L4411 the common output
coordinates may have arbitrary normal components. The physical readout ignores
these, so its jets can be evaluated using the original point in the cube. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.PinTensorResidual

open Bg LiftFlatScore LiftUncutSmoothProof LiftPushforward
noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev canon (e : Sph n) (w : D.OutputCoord → ℝ) : D.OutputCoord → ℝ :=
  fun i => ambientProj e (siteVector i.1 w) i.2

theorem canon_site (e : Sph n) (w : D.OutputCoord → ℝ) (j : Coarse D) :
    siteVector j (canon D e w) = ambientProj e (siteVector j w) := by
  ext i
  simp [canon]

theorem outputAt_canonical (e : Sph n) (w : D.OutputCoord → ℝ)
    (h : ∀ j : Coarse D, |spinNoise D.strength| *
      ‖projection e (siteVector j w)‖ < 1)
    (hg : spinNoise D.strength ≠ 0) :
    let V := D.chart.outputAt e w
    (∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n)) ∧
    (fun i : D.OutputCoord => ((spinNoise D.strength)⁻¹ •
      spinProj (e : Amb n) (V i.1 : Amb n) : Amb n) i.2) = canon D e w := by
  intro V
  have he j : (V j : Amb n) =
      graphPoint e (spinNoise D.strength) (projection e (siteVector j w)) := by
    have hh : |spinNoise D.chart.strength * 1| *
        ‖(1 : ℝ)⁻¹ • projection e (siteVector j w)‖ ≤ 1 := by
      rw [show D.chart.strength = D.strength from rfl, mul_one, inv_one, one_smul]
      exact (h j).le
    have h' := outputAt_eq D.chart e (R := 1) one_ne_zero w j hh
    rw [show D.chart.strength = D.strength from rfl, mul_one, inv_one, one_smul] at h'
    exact h'
  constructor
  · intro j
    rw [he, graphPoint_inner _ _ (inner_projection e _)]
    apply Real.sqrt_pos.mpr
    have h' := (sq_lt_sq₀ (by positivity : 0 ≤ |spinNoise D.strength| *
      ‖projection e (siteVector j w)‖) zero_le_one).mpr (h j)
    rw [mul_pow, sq_abs] at h'
    linarith
  · funext i
    rw [he, graphPoint, SpinAuxPotential.chart_proj_of_graph e (inner_projection e _),
      smul_smul, inv_mul_cancel₀ hg, one_smul]
    rw [projection_apply]
    change spinProj e (siteVector i.1 w) i.2 = ambientProj e (siteVector i.1 w) i.2
    rw [ambientProj_apply]

theorem outputAt_shift (e : Sph n) (w y : D.OutputCoord → ℝ) :
    D.chart.outputAt e (y + (w - canon D e w)) = D.chart.outputAt e y := by
  classical
  have hp (v : D.OutputCoord → ℝ) (j : Coarse D) :
      (spinChartProject e v j : Amb n) = ambientProj e (siteVector j v) := by
    rw [ambientProj_apply]
    change spinProj e (WithLp.toLp 2 fun k => v (j,k)) = _
    congr 1
    ext k
    exact (siteVector_apply j v k).symm
  have hproj (j : Coarse D) : spinChartProject e (y + (w - canon D e w)) j =
      spinChartProject e y j := by
    apply Subtype.ext
    rw [hp, hp, map_add, map_sub, map_add, map_sub,
      canon_site D e, ambientProj_idem, sub_self, add_zero]
  funext j
  unfold LiftChart.outputAt
  exact congrArg (fun t : SpinTangent e =>
    if h : spinGraphChart e (spinNoise D.chart.strength • t) ∈ Metric.sphere 0 1
    then ⟨_, h⟩ else e) (hproj j)

theorem commonVelocity_shift (e : Sph n) (w : D.OutputCoord → ℝ)
    (a : LiftLabel (Coarse D) n) (p : D.CommonCoords) :
    commonVelocity D e a (p.1 + (w-canon D e w),p.2) = commonVelocity D e a p := by
  simp only [commonVelocity, commonCov, LiftUncutSmoothProof.commonMean,
    LiftUncutSmoothProof.commonPrecision, LiftUncutSmoothProof.commonLinear,
    commonPerturbation, commonSource, outputAt_shift D e w]

/-- A jet at the original output representation is a jet of the same size at
the canonical tangent representative. -/
theorem commonVelocity_canonical_jet (e : Sph n) (w : D.OutputCoord → ℝ)
    (a : LiftLabel (Coarse D) n) (z : D.InputCoord → ℝ) (r : ℕ) (K : ℝ)
    (h : LiftFlatScore.JetAt r (commonVelocity D e a) (w,z) K) :
    LiftFlatScore.JetAt r (commonVelocity D e a) (canon D e w,z) K := by
  let b : D.CommonCoords := (w-canon D e w,0)
  let I := ContinuousLinearMap.id ℝ D.CommonCoords
  have he : b + I (canon D e w,z) = (w,z) := by
    ext <;> simp [b,I]
  have hj := LiftFlatScore.JetAt.affine I b
    (show LiftFlatScore.JetAt r (commonVelocity D e a) (b+I (canon D e w,z)) K
      from he ▸ h)
  rw [max_eq_left ContinuousLinearMap.norm_id_le, one_pow, mul_one] at hj
  refine hj.congr (Filter.Eventually.of_forall fun p => ?_)
  change commonVelocity D e a p = commonVelocity D e a (b+I p)
  rw [show b + I p = (p.1 + (w-canon D e w),p.2) by
    ext <;> simp [b,I, add_comm]]
  exact (commonVelocity_shift D e w a p).symm

end
end SigmaModel.PinTensorResidual
