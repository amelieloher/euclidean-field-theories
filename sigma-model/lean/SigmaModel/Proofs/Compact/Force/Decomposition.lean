module

public import SigmaModel.Proofs.Compact.Force.QuadraticBounds
public import SigmaModel.Proofs.Compact.Force.NoiseRemainder
public import SigmaModel.Proofs.Compact.Force.Area

/-!
# Local decomposition of W into the four force terms (P2:L1035–1047).
-/

public section

open Filter ContinuousLinearMap
open scoped Topology Matrix

namespace SigmaModel.CompactForce

open Compact

noncomputable section

variable {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {T : Config g.X n} {V : Config g.Y n}
    {K : Matrix g.X g.X ℝ} {U : Config g.X n → ℝ} {b : ℝ}

theorem graphMean_eq_mean {z : TangentCoords T} {q : Config g.X n}
    (hq : ∀ x, (q x : Amb n) = movingChart z x) (Y : g.Y) :
    graphMean T φ Y z = g.mean φ q Y := by
  simp [graphMean, meanMap_apply, Grid.mean, hq]

theorem W_decomposition (hK : K.transpose = K)
    (hAP : g.A φ K * g.P φ K = (g.Q φ).transpose)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1)
    (hm : ∀ Y, graphMean T φ Y z ≠ 0) :
    g.W φ b U V (T := T) z =
      (normalizedExtension (remainder K U) ∘ movingChart (T := T)) z +
      (ambientQuadratic (g.A φ K) ∘ shiftedGraph T (g.predict φ K V)) z +
      noiseRemainder T φ V z + areaTerm T b z +
      ((∑ Y, ‖(V Y : Amb n)‖ ^ 2 / 2) -
        ambientQuadratic (g.A φ K) (g.predict φ K V)) := by
  let q : Config g.X n := fun x => ⟨movingChart z x,
    Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact SpinOutput.norm_graph _ _ (hz x).le)⟩
  have hq : ∀ x, (q x : Amb n) = movingChart z x := fun x => rfl
  have he : movingChart z = fun x => (q x : Amb n) := (funext hq).symm
  have hnoise (Y : g.Y) : g.noiseChord φ q V Y ^ 2 / 2 =
      ‖g.mean φ q Y - (V Y : Amb n)‖ ^ 2 / 2 +
        noiseCorrection (meanDefects (V Y : Amb n) (graphMean T φ Y) z) := by
    rw [Grid.noiseChord, noiseCorrection_identity _ _ (by rw [← graphMean_eq_mean hq]; exact hm Y)]
    rw [meanDefects, graphMean_eq_mean hq]
  have hquad := quadratic_observation_identity g φ K hK hAP V (fun x => (q x : Amb n))
  have hquad' : spinQuadratic K q = ambientQuadratic K (fun x => (q x : Amb n)) := rfl
  have hmean (Y : g.Y) : kernelAction (g.Q φ) (fun x => (q x : Amb n)) Y = g.mean φ q Y := rfl
  simp only [Function.comp_apply]
  rw [Grid.W, he, normalizedExtension_at_spin, normalizedExtension_at_spin, areaTerm_eq]
  rw [Grid.Wzero]
  simp_rw [hnoise, Finset.sum_add_distrib]
  unfold noiseRemainder
  rw [remainder, hquad']
  have hshift : shiftedGraph T (g.predict φ K V) z =
      (fun x => (q x : Amb n)) - g.predict φ K V := by
    simp [shiftedGraph, he]
  rw [hshift]
  simp_rw [hmean] at hquad
  linarith only [hquad]

theorem W_decomposition_germ (hK : K.transpose = K)
    (hAP : g.A φ K * g.P φ K = (g.Q φ).transpose)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1)
    (hm : ∀ Y, graphMean T φ Y z ≠ 0) :
    g.W φ b U V (T := T) =ᶠ[𝓝 z]
      (fun t => (normalizedExtension (remainder K U) ∘ movingChart (T := T)) t +
        (ambientQuadratic (g.A φ K) ∘ shiftedGraph T (g.predict φ K V)) t +
        noiseRemainder T φ V t + areaTerm T b t +
        ((∑ Y, ‖(V Y : Amb n)‖ ^ 2 / 2) -
          ambientQuadratic (g.A φ K) (g.predict φ K V))) := by
  have hnear : ∀ᶠ t : TangentCoords T in 𝓝 z, ∀ x, ‖t x‖ < 1 := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).norm.continuousAt.eventually_lt continuousAt_const (hz i)
  have hmean : ∀ᶠ t : TangentCoords T in 𝓝 z, ∀ Y, graphMean T φ Y t ≠ 0 := by
    rw [Filter.eventually_all]
    intro Y
    exact (graphMean_smooth z hz Y).continuousAt.eventually_ne (hm Y)
  filter_upwards [hnear, hmean] with t ht ht'
  exact W_decomposition hK hAP t ht ht'

end
end SigmaModel.CompactForce
