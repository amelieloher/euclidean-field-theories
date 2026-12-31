module

public import SigmaModel.Proofs.Drift.MapMatching.ChartVertices
public import SigmaModel.Proofs.Drift.Finite.PartitionJets
import SigmaModel.Proofs.Drift.FiniteJoint.Phase
import SigmaModel.Proofs.Drift.FiniteJoint.Ray
import SigmaModel.Proofs.Drift.FiniteJoint.Chart

/-!
# Leading quadratic vertices, L2182–L2192 and L2304–L2308

The kinetic and tangent Gram entries have their quadratic terms in the
common chart. Higher products of tangent Gram entries start at degree four.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapMatching

open DriftFinite DriftFiniteJoint

private theorem small_radial {d : ℕ} (u : Amb d) :
    ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 * ‖u‖^2 ≤ 1/4 := by
  have h : Continuous (fun t : ℝ => t^2 * ‖u‖^2) := by fun_prop
  exact (h.continuousAt.eventually_lt continuousAt_const (by norm_num)).mono
    fun _ hx => hx.le

theorem vertexGram_radial {d : ℕ} (u v : Amb d) :
    (fun t : ℝ => vertexGram (t • u) (t • v)) =ᶠ[𝓝 0]
      fun t => 1 + t^2 * scaledChord u v (t^2) := by
  filter_upwards [small_radial u,small_radial v] with t hu hv
  have hn (u : Amb d) : ‖t • u‖^2 = t^2 * ‖u‖^2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [vertexGram_chart _ _ (by rw [hn]; exact hu) (by rw [hn]; exact hv)]
  exact scaledChord_chart u v t hu hv

@[expose] noncomputable def tangentQuadraticPath {d : ℕ} (o u v : Amb d) (s : ℝ) : ℝ :=
  scaledChord u v s - scaledChord o u s - scaledChord o v s -
    s * scaledChord o u s * scaledChord o v s

theorem vertexTang_radial {d : ℕ} (o u v : Amb d) :
    (fun t : ℝ => vertexTang (t • o) (t • u) (t • v)) =ᶠ[𝓝 0]
      fun t => t^2 * tangentQuadraticPath o u v (t^2) := by
  filter_upwards [vertexGram_radial u v,vertexGram_radial o u,vertexGram_radial o v]
    with t huv hou hov
  unfold vertexTang tangentQuadraticPath
  rw [huv,hou,hov]
  ring

theorem tangentQuadraticPath_smooth {d : ℕ} (o u v : Amb d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (tangentQuadraticPath o u v) := by
  have h (x y : Amb d) : ContDiff ℝ (↑(⊤ : ℕ∞)) (scaledChord x y) :=
    scaledChord_smooth.comp (show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s : ℝ => ((x,y),s)) by fun_prop)
  exact (((h u v).sub (h o u)).sub (h o v)).sub ((contDiff_id.mul (h o u)).mul (h o v))

theorem tangentQuadraticPath_zero {d : ℕ} (o u v : Amb d) :
    tangentQuadraticPath o u v 0 = inner ℝ (u-o) (v-o) := by
  simp only [tangentQuadraticPath, scaledChord, height, clipped, zero_mul, sub_zero,
    Real.sqrt_one, mul_one]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm u o]
  ring

theorem tangent_vertex_ray_two {d : ℕ} (o u v : Amb d) :
    iteratedDeriv 2 (fun t : ℝ => vertexTang (t • o) (t • u) (t • v)) 0 =
      2 * inner ℝ (u-o) (v-o) := by
  rw [(vertexTang_radial o u v).iteratedDeriv_eq 2]
  have h := radial_jet (tangentQuadraticPath o u v) (tangentQuadraticPath_smooth o u v) 0
  norm_num [driftFiniteCoeff] at h
  rw [tangentQuadraticPath_zero] at h
  linarith

end SigmaModel.DriftMapMatching
