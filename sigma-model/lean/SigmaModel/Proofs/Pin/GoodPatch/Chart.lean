module

public import SigmaModel.Proofs.Lift.Edge.Chart
public import SigmaModel.Defs.Lift.Coherent

/-! Reading a common completion for PinGoodPatchResidual, L4551–L4552. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.PinGoodPatch

open Bg

variable {n L : ℕ} [NeZero L]

/-- The coherent pair is represented in the common chart on the indicated smaller input box.
The input bound is expressed using the parent tangent projection. -/
theorem common_read_of_coherent (D : LiftStepData n L) (e : Sph n)
    (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (hb : Real.exp 1 ≤ D.strength) (hcoh : D.chart.IsCoherent e V)
    (hp : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n))
    (hz : ∀ x, ‖(spinNoise D.strength)⁻¹ • Bg.spinProj
      (V (D.chart.parent x) : Amb n) (q x : Amb n)‖ ≤ Real.log D.strength ^ 50) :
    ∃ p ∈ D.commonBox 50, D.commonRead e p = (q, V) := by
  classical
  let p : D.CommonCoords :=
    (fun j => ((spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n)
      (V j.1 : Amb n) : Amb n) j.2,
      (D.chart.commonFrame e V)ᵀ *ᵥ D.chart.coordinates q V)
  have hbpos := (Real.exp_pos 1).trans_le hb
  have hs : 1 ≤ Real.log D.strength := (Real.le_log_iff_exp_le hbpos).2 hb
  have hanti (x : (liftAux L D.strength).Grp 0) :
      -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) :=
    (by norm_num : (-1 : ℝ) < 0).trans (hcoh _).1
  refine ⟨p, ?_, ?_⟩
  · change ‖p.1‖ ≤ Real.log D.strength ^ 45 ∧ ‖p.2‖ ≤ Real.log D.strength ^ (50 : ℝ)
    rw [show (50 : ℝ) = (50 : ℕ) by norm_num, Real.rpow_natCast]
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_,
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_⟩
    · exact (PiLp.norm_apply_le _ _).trans (hcoh j.1).2
    · let z := D.chart.coordinates q V
      let O := D.chart.commonFrame e V
      have h := LiftVelocity.coordinatesAt_frame_transpose D.chart e V z j.1
      have han : -1 < inner ℝ (V (D.chart.parent j.1) : Amb n) (e : Amb n) := by
        rw [real_inner_comm]
        exact hanti _
      have hh := (ShortestRotation.proof n (V (D.chart.parent j.1)) e han).1
      change |(Oᵀ *ᵥ z) j| ≤ _
      calc
        _ ≤ ‖LiftFlat.coordinatesAt (Oᵀ *ᵥ z) j.1‖ := PiLp.norm_apply_le _ _
        _ = ‖LiftFlat.coordinatesAt z j.1‖ := by rw [h, hh]
        _ ≤ _ := hz _
  · have hout : D.chart.outputAt e p.1 = V := by
      funext j
      have hg : spinNoise D.strength ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.2 hbpos).ne'
      have hproj : (spinChartProject e p.1 j : Amb n) =
          (spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n) (V j : Amb n) := by
        change Bg.spinProj (e : Amb n) ((spinNoise D.strength)⁻¹ •
          Bg.spinProj (e : Amb n) (V j : Amb n)) = _
        rw [Bg.ZonalWeighted.proj_smul]
        have horth := Bg.ZonalWeighted.height_proj e (V j : Amb n)
        change inner ℝ (e : Amb n) (Bg.spinProj (e : Amb n) (V j : Amb n)) = 0 at horth
        conv_lhs => rw [Bg.spinProj, horth, zero_smul, sub_zero]
      have hv : Bg.spinGraphChart e
          (spinNoise D.strength • spinChartProject e p.1 j) = (V j : Amb n) := by
        change Bg.ZonalWeighted.graph e
          (spinNoise D.strength • (spinChartProject e p.1 j : Amb n)) = _
        rw [hproj, smul_smul, mul_inv_cancel₀ hg, one_smul]
        exact Bg.ZonalWeighted.graph_proj e (V j) (hcoh j).1.le
      unfold LiftChart.outputAt
      change (if h : Bg.spinGraphChart e
        (spinNoise D.strength • spinChartProject e p.1 j) ∈ Metric.sphere 0 1 then
        ⟨_, h⟩ else e) = V j
      simp only [hv, (V j).property, dite_true]
    unfold LiftStepData.commonRead
    rw [hout]
    change (D.chart.read V (D.chart.commonFrame e V *ᵥ
      ((D.chart.commonFrame e V)ᵀ *ᵥ D.chart.coordinates q V)), V) = _
    rw [LiftVelocity.frame_mul_transpose D.chart e V hanti]
    congr 1
    apply LiftChartReadout.proof D.chart hb
    intro x
    exact ⟨hp x, (hz x).trans (pow_le_pow_right₀ hs (by decide))⟩

end SigmaModel.PinGoodPatch
