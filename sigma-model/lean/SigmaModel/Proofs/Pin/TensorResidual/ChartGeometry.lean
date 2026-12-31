module

public import SigmaModel.Proofs.Lift.Pushforward.CoordinateScore
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets
public import SigmaModel.Proofs.Pin.TensorResidual.InverseRegularity
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Open-chart derivatives and the clipped extension for PinTensorResidual
(L4407 and L4485–L4493). The ambient normal modes are projected out. -/

public section

open scoped Matrix RealInnerProductSpace Topology
open ContinuousLinearMap Filter
namespace SigmaModel.PinTensorResidual

open Bg LiftPushforward
open LiftFlatScore (siteVector siteVector_apply)
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

omit [Fintype Y] [DecidableEq X] in
/-- Smooth clipped readout into the ambient spin configuration. -/
theorem read_smooth (S : ChartScale D) :
    ContDiff ℝ (⊤ : ENat) (fun z => ambientConfig (D.read V z)) := by
  have hsmall : noise D * (2 * (scale D ^ 3) ^ 20) < 1 := by
    rw [← pow_mul]
    norm_num
    linarith [S.small]
  apply contDiff_pi.mpr
  intro x
  apply (contDiff_piLp 2).mpr
  intro j
  let L := (EuclideanSpace.proj j).comp
    (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n)
  exact (LiftUncut.read_comp_jets D V S.noise_pos.le S.log_pos.le hsmall L L.contDiff).1

omit [Fintype Y] [DecidableEq X] in
/-- The derivative of the clipped readout agrees with the open graph differential
strictly inside the clipping plateau. -/
theorem read_fderiv_eq_open (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60) (x : X) :
    fderiv ℝ (fun y => (D.read V y x : Amb n)) z =
      fderiv ℝ (fun y => D.openRead V y x) z := by
  have hc : Continuous (fun y : Coords X n => ‖spinChartProject (pole D V x) y x‖) := by
    simp_rw [chartProject_eq]
    exact ((SpinOutput.project (pole D V x)).continuous.comp (siteVector x).continuous).norm
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (hz x)] with y hy
  have hs : 0 < scale D ^ 3 := pow_pos (zero_lt_one.trans S.log_pos) _
  have hsmall : noise D * (2 * (scale D ^ 3) ^ 20) < 1 := by
    rw [← pow_mul]
    norm_num
    linarith [S.small]
  rw [LiftChart.read, LiftChart.openRead, (SpinOutput.chart_point_graph _ S.noise_pos.le
    hs hsmall).1, (SpinOutput.clip_properties _ hs).2.2]
  simpa [← pow_mul] using hy.le

omit [Fintype Y] [DecidableEq X] in
/-- Pullback at a tangent coordinate kills normal directions in the differential. -/
theorem read_deriv_projected (S : ChartScale D) (z v : Coords X n) :
    fderiv ℝ (fun y => ambientConfig (D.read V y)) z (D.tangent V *ᵥ v) =
      fderiv ℝ (fun y => ambientConfig (D.read V y)) z v := by
  let Q := fun y => ambientConfig (D.read V y)
  let T := D.tangent V
  let L := T.mulVecLin.toContinuousLinearMap
  have hQ : Differentiable ℝ Q := (read_smooth D V S).differentiable (by simp)
  have he : Q ∘ L = Q := funext fun y => congrArg ambientConfig (read_projected D V y)
  have hd := (hQ (L z)).hasFDerivAt.comp z L.hasFDerivAt
  rw [he] at hd
  have hh := congrArg (fun F : Coords X n →L[ℝ] (X → Amb n) => F v) hd.fderiv
  have hi : fderiv ℝ Q (T *ᵥ z) = fderiv ℝ Q z := by
    let b := T *ᵥ z - z
    have he' (y : Coords X n) : Q (y+b) = Q y := by
      change ambientConfig (D.read V (y+b)) = ambientConfig (D.read V y)
      rw [← read_projected D V (y+b), ← read_projected D V y]
      simp [b, T, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, tangent_idem]
    have hz : z+b = T *ᵥ z := by dsimp [b]; abel
    have h := (hQ (z+b)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const b)
    have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun y => (he' y).symm)
    simpa [hz] using h'.unique (hQ z).hasFDerivAt
  change fderiv ℝ Q z v = fderiv ℝ Q (T *ᵥ z) (T *ᵥ v) at hh
  rw [hi] at hh
  exact hh.symm

omit [Fintype Y] [DecidableEq X] in
/-- The readout derivative has tangent values because the readout lies on the
unit sphere at every input coordinate. -/
theorem read_deriv_tangent (S : ChartScale D) (z v : Coords X n) (x : X) :
    inner ℝ (D.read V z x : Amb n)
      (fderiv ℝ (fun y => ambientConfig (D.read V y)) z v x) = 0 := by
  let P := (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n)
  have hQ := (read_smooth D V S).differentiable (by simp) z
  have hd := P.hasFDerivAt.comp z hQ.hasFDerivAt
  apply Tools.inner_hasFDerivAt_of_norm_const hd (c := 1) _ v
  exact Eventually.of_forall fun y => by simp [P, ambientConfig]

end
end SigmaModel.PinTensorResidual
