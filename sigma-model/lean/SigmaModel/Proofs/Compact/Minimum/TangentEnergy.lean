module

public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Compact.Minimum.Graph
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smoothness of the fixed-pole tangent energy, P2:L997–1002, L1033.

The coordinate-domain bound supplies a chart and nonzero block means at
every point of the minimization ball.
-/

public section

open scoped ENat Topology

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ}

/-- At a coordinate with all tangent norms below one, the graph readout is smooth. -/
theorem movingChart_smooth {X : Type*} [Fintype X] (T : Config X n)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) movingChart z := by
  apply contDiffAt_pi.mpr
  intro x
  exact (graph_contDiffAt (T x) (z x) (hz x)).comp z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => Bg.SpinTangent (T i)) x).contDiff.contDiffAt

private theorem movingChart_spin {X : Type*} {T : Config X n} (z : TangentCoords T)
    (hz : ∀ x, ‖z x‖ ≤ 1) :
    ∃ q : Config X n, ∀ x, (q x : Amb n) = movingChart z x :=
  ⟨fun x => ⟨movingChart z x, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact SpinOutput.norm_graph (T x) (z x) (hz x)⟩, fun _ => rfl⟩

/-- Smoothness on the nonzero-mean part of the tangent graph. -/
theorem tangentEnergy_smooth (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ)
    (U : Config g.X n → ℝ) (V : Config g.Y n) (T : Config g.X n)
    (hU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalizedExtension U)
      (ambientChart (chart τ)))
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) (q : Config g.X n)
    (hq : ∀ x, (q x : Amb n) = movingChart z x) (hc : q ∈ chart τ)
    (hm : ∀ Y, g.mean φ q Y ≠ 0) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g.W φ b U V) z := by
  let m (w : TangentCoords T) (Y : g.Y) := ∑ x, g.Q φ Y x • movingChart w x
  have he (Y : g.Y) : m z Y = g.mean φ q Y := by simp [m, Grid.mean, hq]
  have hmc := movingChart_smooth T z hz
  have hq' : movingChart z ∈ ambientChart (chart τ) := by
    rw [← funext hq]
    exact chart_ambient_coe _ hc
  have hreg := ((hU _ hq').contDiffAt
    ((isOpen_ambientChart (isOpen_chart τ)).mem_nhds hq')).comp z hmc
  have hobs (Y : g.Y) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w => ‖(V Y : Amb n) - hat (m w Y)‖ ^ 2 / 2) z := by
    have hms : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => m w Y) z := by
      apply ContDiffAt.sum
      intro x _
      exact ((graph_contDiffAt (T x) (z x) (hz x)).comp z
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun i => Bg.SpinTangent (T i)) x).contDiff.contDiffAt).const_smul _
    have hb : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => hat (m w Y)) z :=
      ContDiffAt.comp (g := hat) z (hat_contDiffAt (he Y ▸ hm Y)) hms
    exact ((contDiffAt_const.sub hb).norm_sq (𝕜 := ℝ)).div_const 2
  have harea (x : g.X) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : TangentCoords T => Real.log (1 - ‖w x‖ ^ 2)) z := by
    have hp : 0 < 1 - ‖z x‖ ^ 2 := by nlinarith [hz x, norm_nonneg (z x)]
    exact (contDiffAt_const.sub
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun i => Bg.SpinTangent (T i)) x).contDiff.contDiffAt.norm_sq (𝕜 := ℝ))).log hp.ne'
  have hs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w => normalizedExtension U (movingChart w) +
        ∑ Y, ‖(V Y : Amb n) - hat (m w Y)‖ ^ 2 / 2 +
        (∑ x, Real.log (1 - ‖w x‖ ^ 2)) / (2 * b)) z :=
    (hreg.add (ContDiffAt.sum fun Y _ => hobs Y)).add
      ((ContDiffAt.sum fun x _ => harea x).div_const _)
  apply hs.congr_of_eventuallyEq
  have hnear : ∀ᶠ w : TangentCoords T in 𝓝 z, ∀ x, ‖w x‖ < 1 := by
    apply Filter.eventually_all.mpr
    intro x
    exact (((continuous_apply x).norm).continuousAt.eventually_lt continuousAt_const (hz x))
  filter_upwards [hnear] with w hw
  obtain ⟨q', hq'⟩ := movingChart_spin w (fun x => (hw x).le)
  have he' : movingChart w = fun x => (q' x : Amb n) :=
    funext fun x => (hq' x).symm
  rw [Grid.W, he', normalizedExtension_coe, normalizedExtension_coe]
  simp [Grid.Wzero, Grid.noiseChord, Grid.mean, m, hq']

end

end SigmaModel.CompactMinimumTools

