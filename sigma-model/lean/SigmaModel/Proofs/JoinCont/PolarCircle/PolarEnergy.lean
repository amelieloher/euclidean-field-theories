module

public import SigmaModel.Statements.JoinCont.Polar
public import SigmaModel.Proofs.JoinCont.PolarCircle.LogPolar

/-! # `JoinContPolarEnergy`, P2:L4158–4219

The half Dirichlet energy of an annulus is the half `L²` norm of the two coordinate
derivatives in logarithmic polar coordinates. The origin is never read.
-/

public section

open MeasureTheory Set

namespace SigmaModel

namespace JoinContPolarEnergy

variable {R ρ : ℝ} {v : JoinContField}

/-- Points of logarithmic radius at most `log R` lie in the region of regularity. -/
theorem polar_mem_region (hR : Real.exp ρ ≤ R) (θ : ℝ) : joinPolar ρ θ ∈ joinContRegion R := by
  rw [joinContRegion, mem_ball_zero_iff, norm_polar_eq_exp]
  linarith

theorem hasFDerivAt_field (hv : JoinContRegular R v) (hR : Real.exp ρ ≤ R) (θ : ℝ) :
    HasFDerivAt v (fderiv ℝ v (joinPolar ρ θ)) (joinPolar ρ θ) :=
  ((hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds (polar_mem_region hR θ))).differentiableAt
    (by norm_num)).hasFDerivAt

theorem radialDeriv_eq (hv : JoinContRegular R v) (hR : Real.exp ρ ≤ R) (θ : ℝ) :
    joinRadialDeriv v ρ θ = fderiv ℝ v (joinPolar ρ θ) (joinPolar ρ θ) :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => joinPolar t θ) ρ (hasFDerivAt_field hv hR θ)
    (hasDerivAt_polar_radius ρ θ)).deriv

theorem angularDeriv_eq (hv : JoinContRegular R v) (hR : Real.exp ρ ≤ R) (θ : ℝ) :
    joinAngularDeriv v ρ θ =
      fderiv ℝ v (joinPolar ρ θ) (joinPolar ρ (θ + Real.pi / 2)) :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => joinPolar ρ t) θ (hasFDerivAt_field hv hR θ)
    (hasDerivAt_polar_angle ρ θ)).deriv

end JoinContPolarEnergy

open JoinContPolarEnergy in
/-- Conformal log-polar energy identity. -/
theorem JoinContPolarEnergy.proof : JoinContPolarEnergy.Stmt := by
  intro R ρ₀ ρ₁ h hR v hv
  have hsub : Metric.closedBall (0 : E2) (Real.exp ρ₁) ⊆ joinContRegion R :=
    Metric.closedBall_subset_ball (by linarith)
  unfold joinContEnergy
  rw [integral_annulus_logPolar h ((joinCont_density_cont hv).mono hsub),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  rw [uIcc_of_le h] at hρ
  have hρR : Real.exp ρ ≤ R := (Real.exp_le_exp.2 hρ.2).trans hR
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [smul_eq_mul, exp_sq_mul_density, radialDeriv_eq hv hρR, angularDeriv_eq hv hρR]

end SigmaModel
