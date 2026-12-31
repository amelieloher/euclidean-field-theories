module

public import SigmaModel.Proofs.Pin.TensorResidual.OutputShift
public import SigmaModel.Proofs.Lift.JointDivergence.Data

/-! Geometry of the common output cube and clipped input, L4407–L4411.
The normal translation keeps the representative used for the uniform jets. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.PinTensorResidual

open Bg LiftFlatScore LiftUncutSmoothProof LiftPushforward
noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

structure CubeOutput (e : Sph n) (w : D.OutputCoord → ℝ) : Prop where
  positive : ∀ j, 0 < inner ℝ (e : Amb n) (D.chart.outputAt e w j : Amb n)
  small : ∀ j, ‖spinProj e (D.chart.outputAt e w j : Amb n)‖ ≤ 1/2
  canonical : (fun i : D.OutputCoord => ((spinNoise D.strength)⁻¹ •
    spinProj (e : Amb n) (D.chart.outputAt e w i.1 : Amb n) : Amb n) i.2) =
    canon D e w

theorem cube_output (hr : ChartReady D) (e : Sph n) (w : D.OutputCoord → ℝ)
    (hw : ‖w‖ ≤ Real.log D.strength ^ 45) :
    CubeOutput D e w := by
  let g := spinNoise D.strength
  have hg := noise_pos hr
  have hs := (LiftJointDivergenceProof.ready_scales hr).2
  have hproj (j : Coarse D) : ‖projection e (siteVector j w)‖ ≤
      n * Real.log D.strength ^ 60 := by
    calc
      _ ≤ ‖siteVector j w‖ := ((projection e).le_opNorm _).trans
        (by simpa using mul_le_of_le_one_left (norm_nonneg _) (projection_norm e))
      _ ≤ n * ‖w‖ := ((siteVector j).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (siteVector_norm j) (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hw.trans (pow_le_pow_right₀ hr.hs (by decide))) (Nat.cast_nonneg _)
  have hsmall (j : Coarse D) : |g| * ‖projection e (siteVector j w)‖ < 1/2 := by
    rw [abs_of_pos hg]
    calc
      _ ≤ g * (n * Real.log D.strength ^ 60) :=
        mul_le_mul_of_nonneg_left (hproj j) hg.le
      _ = n * (g * radius D) := by unfold radius; ring
      _ < n * (8*(n+2:ℝ))⁻¹ + 1/16 := by
        have h := mul_le_mul_of_nonneg_left hr.scale_small.le (Nat.cast_nonneg n)
        change (n:ℝ) * (g * radius D) ≤ _ at h
        linarith
      _ ≤ 1/2 := by
        rw [← div_eq_mul_inv]
        have h : (n:ℝ) / (8*(n+2:ℝ)) ≤ 1/8 := by
          apply (div_le_iff₀ (by positivity)).2
          linarith
        linarith
  obtain ⟨hV,hcanon⟩ := outputAt_canonical D e w
    (fun j => (hsmall j).trans (by norm_num)) hg.ne'
  refine ⟨hV, ?_, hcanon⟩
  intro j
  have he : (D.chart.outputAt e w j : Amb n) =
      graphPoint e g (projection e (siteVector j w)) := by
    have hh : |spinNoise D.chart.strength * 1| *
        ‖(1 : ℝ)⁻¹ • projection e (siteVector j w)‖ ≤ 1 := by
      rw [show D.chart.strength = D.strength from rfl, mul_one, inv_one, one_smul]
      exact (hsmall j).le.trans (by norm_num)
    have h := outputAt_eq D.chart e (R := 1) one_ne_zero w j hh
    rw [show D.chart.strength = D.strength from rfl, mul_one, inv_one, one_smul] at h
    exact h
  rw [he, graphPoint, SpinAuxPotential.chart_proj_of_graph e (inner_projection e _),
    norm_smul, Real.norm_eq_abs]
  exact (hsmall j).le

/-- The clipping plateau is well inside the open parent chart. -/
theorem chart_scale (hr : ChartReady D) : ChartScale D.chart := by
  refine ⟨by change 1 < Real.log D.strength; linarith [hr.log_ge], noise_pos hr, ?_⟩
  change 2 * spinNoise D.strength * Real.log D.strength ^ 60 < 1/2
  have ht := hr.scale_small
  change spinNoise D.strength * Real.log D.strength ^ 60 < _ at ht
  have he : (8*(n+2:ℝ))⁻¹ ≤ (16:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith [ht.trans_le he]

/-- Every clipped read lies on the positive parent hemisphere with tangent
component smaller than one half. -/
theorem read_small (hr : ChartReady D) (V : Config (Coarse D) n)
    (z : D.InputCoord → ℝ) (x : Fine D) :
    0 < inner ℝ (V (D.chart.parent x) : Amb n) (D.chart.read V z x : Amb n) ∧
    ‖spinProj (V (D.chart.parent x)) (D.chart.read V z x : Amb n)‖ ≤ 1/2 := by
  let e := V (D.chart.parent x)
  let g := spinNoise D.strength
  let t := spinChartClip (Real.log D.strength ^ 3) (spinChartProject e z x)
  have hg := noise_pos hr
  have hσ : 0 < Real.log D.strength ^ 3 := pow_pos (zero_lt_one.trans_le hr.hs) _
  have hs : g * (2 * (Real.log D.strength ^ 3) ^ 20) < 1/2 := by
    rw [← pow_mul]
    norm_num
    have h := (chart_scale D hr).small
    change 2*g*Real.log D.strength ^ 60 < 1/2 at h
    linarith
  have ht := (SpinOutput.clip_properties e hσ).2.1 (spinChartProject e z x)
  have hp : ‖g • (t : Amb n)‖ < 1/2 := by
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    exact (mul_le_mul_of_nonneg_left ht hg.le).trans_lt hs
  have hperp : inner ℝ (e : Amb n) (t : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp t.property
  have he : (D.chart.read V z x : Amb n) =
      Real.sqrt (1-‖g • (t : Amb n)‖^2) • (e : Amb n) + g • (t : Amb n) := by
    change (spinChartPoint e g (Real.log D.strength ^ 3)
      (spinChartProject e z x) : Amb n) = _
    rw [(SpinOutput.chart_point_graph e hg.le hσ (hs.trans (by norm_num))).1]
    rfl
  constructor
  · change 0 < inner ℝ (e : Amb n) (D.chart.read V z x : Amb n)
    rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right, hperp,
      mul_zero, add_zero, real_inner_self_eq_norm_sq, show ‖(e : Amb n)‖ = 1 by simp,
      one_pow, mul_one]
    apply Real.sqrt_pos.mpr
    nlinarith [norm_nonneg (g • (t : Amb n))]
  · change ‖spinProj e (D.chart.read V z x : Amb n)‖ ≤ _
    rw [he, SpinAuxPotential.chart_proj_of_graph e hperp]
    exact hp.le

end
end SigmaModel.PinTensorResidual
