module

public import SigmaModel.Proofs.Step.WindowRetained.Path
public import SigmaModel.Proofs.Step.Tail.SampleChart
public import SigmaModel.Proofs.Exp.Integrands.Incoming

/-! The sampled chart on arbitrary unmarked attachment sets, LowWindowRetainedBound, L2026–L2034.
The chart-support argument adapts Step/OrbitDomination/Sample.lean in this project. -/

public section

namespace SigmaModel.WindowRetained

open Classical GaussianCoordinates LiftFlatScore Filter
open scoped Topology

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (B : Finset G')

/-- The sample coordinate before chart readout, in the absence of marks. -/
@[expose] noncomputable def sampleCoord (V : Config G' n)
    (Z : X.free B ∅ × Fin n → ℝ) (x : X.free B ∅) : Amb n :=
  X.mu ⟨B, ∅, V, X.parent V⟩ x +
    X.eps • tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))

/-- The unmarked sample agrees with the graph readout of this coordinate. -/
theorem sample_chart_eq (V : Config G' n) (Z : X.free B ∅ × Fin n → ℝ)
    (x : X.free B ∅) :
    (X.calmState B V Z).q x = chartSpin (X.parent V x) (sampleCoord X B V Z x) := by
  rw [StepOn.calmState]
  change X.sample B ∅ V (fun y => X.parent V y) Z x = _
  unfold StepOn.sample
  simp only [x.property, dite_true, tangentSample, sampleCoord]
  rw [mu_unmarked X B V]

/-- The unmarked coordinate lies in the tangent plane of its parent. -/
theorem sampleCoord_tangent (V : Config G' n) (Z : X.free B ∅ × Fin n → ℝ)
    (x : X.free B ∅) : sampleCoord X B V Z x ∈ Bg.SpinTangent (X.parent V x) := by
  unfold sampleCoord
  apply Submodule.add_mem
  · simp only [StepOn.mu, x.property, dite_true, tangentMean]
    exact Submodule.neg_mem _ (tang_mem _ _)
  · exact Submodule.smul_mem _ _ (tang_mem _ _)

/-- A tangent chart coordinate is small whenever its graph readout is within 1/8 of the pole. -/
theorem chart_coord_small {T : Sph n} {w : Amb n}
    (hw : w ∈ Bg.SpinTangent T) (hc : ‖(chartSpin T w : Amb n) - T‖ ≤ 1 / 8) :
    ‖w‖ ≤ 1 / 8 := by
  have ht := tang_eq_self T ⟨w, hw⟩
  change tang (T : Amb n) w = w at ht
  have hdom : ‖tang (T : Amb n) w‖ ≤ 1 := by
    by_contra! h
    rw [chartSpin, dite_eq_right (not_le.mpr h)] at hc
    change ‖-(T : Amb n) - T‖ ≤ 1 / 8 at hc
    rw [show -(T : Amb n) - T = (-2 : ℝ) • (T : Amb n) by module,
      norm_smul, norm_eq_of_mem_sphere] at hc
    norm_num at hc
  have hproj : tangL (T : Amb n) ((chartSpin T w : Amb n) - T) = w := by
    rw [map_sub]
    change tang (T : Amb n) (chartSpin T w : Amb n) - tang (T : Amb n) T = w
    rw [TransferSmooth.tang_chartSpin T w hdom, ht]
    simp [tang, norm_eq_of_mem_sphere]
  rw [← hproj]
  exact (DensityTransferBound.tang_norm_le T _).trans hc

/-- On a nonzero attachment cutoff each sampled coordinate in its angular support is small. -/
theorem att_sampleCoord_small (V : Config G' n) (Z : X.free B ∅ × Fin n → ℝ)
    (P : Finset G') (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hatt : X.att (X.calmState B V Z) P ≠ 0) (x : X.free B ∅)
    (hx : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P) :
    ‖sampleCoord X B V Z x‖ ≤ 1 / 8 := by
  have hsq := IntegrandBounded.att_small X B ∅ V hK hatt x x.property hx
  have hc : ‖((X.calmState B V Z).q x : Amb n) - X.parent V x‖ ≤ 3 * X.Kc * X.u :=
    (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 3 * X.Kc * X.u)).mp hsq
  rw [sample_chart_eq X B V Z x] at hc
  exact chart_coord_small (sampleCoord_tangent X B V Z x) (hc.trans hcap)

/-- If a sampled coordinate in the attachment set is large, continuity of that coordinate
makes the whole masked integrand vanish on a neighborhood. -/
theorem att_large_coord_germ {D : Type*} [NormedAddCommGroup D]
    (V : D → Config G' n) (Z : X.free B ∅ × Fin n → ℝ) (P : Finset G')
    (a : D) (x : X.free B ∅) (hx : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P)
    (hK : 0 < X.Kc * X.u) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hc : ContinuousAt (fun y => sampleCoord X B (V y) Z x) a)
    (hlarge : 1 / 3 < ‖sampleCoord X B (V a) Z x‖) :
    (fun y => X.att (X.calmState B (V y) Z) P) =ᶠ[𝓝 a] fun _ => 0 := by
  filter_upwards [continuousAt_const.eventually_lt hc.norm hlarge] with y hy
  by_contra h
  have hs := att_sampleCoord_small X B (V y) Z P hK hcap h x hx
  linarith

end SigmaModel.WindowRetained
