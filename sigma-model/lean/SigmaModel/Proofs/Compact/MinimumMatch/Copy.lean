module

public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry
public import SigmaModel.Proofs.Tools.CommonChart.Differential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Copy the minimizing spins into the comparison chart, P2:L1070–1074.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact
open scoped Topology

theorem project_le_chord {n : ℕ} (e q : Sph n) :
    ‖SpinOutput.project e q‖ ≤ ‖(q : Amb n) - e‖ := by
  have hz : SpinOutput.project e (e : Amb n) = 0 := by
    apply Subtype.ext
    simp [SpinOutput.project_coe, Bg.spinProj]
  have h := SpinOutput.project_norm_le e ((q : Amb n) - e)
  rw [map_sub, hz, sub_zero] at h
  exact h

theorem graph_chord {n : ℕ} (e : Sph n) (z : Bg.SpinTangent e) (hz : ‖z‖ ≤ 1) :
    ‖Bg.spinGraphChart e z - (e : Amb n)‖ ≤ 2 * ‖z‖ := by
  rw [Bg.spinGraphChart, show Real.sqrt (1 - ‖z‖ ^ 2) • (e : Amb n) + (z : Amb n) -
      (e : Amb n) = (Real.sqrt (1 - ‖z‖ ^ 2) - 1) • (e : Amb n) + (z : Amb n) by
    rw [sub_smul, one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, Tools.spin_norm, mul_one]
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : Real.sqrt (1 - ‖z‖ ^ 2) ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  have h3 : 1 - ‖z‖ ≤ Real.sqrt (1 - ‖z‖ ^ 2) := by
    apply (Real.le_sqrt (by linarith) h1).2
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  rw [abs_of_nonpos (sub_nonpos.mpr h2)]
  change -(√(1 - ‖z‖ ^ 2) - 1) + ‖z‖ ≤ 2 * ‖z‖
  linarith

theorem graph_height {n : ℕ} (e : Sph n) (z : Bg.SpinTangent e) :
    inner ℝ (e : Amb n) (Bg.spinGraphChart e z) = Real.sqrt (1 - ‖z‖ ^ 2) := by
  have hz : inner ℝ (e : Amb n) (z : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  simp [Bg.spinGraphChart, inner_add_right, real_inner_smul_right, hz]

theorem project_graph {n : ℕ} (e : Sph n) (z : Bg.SpinTangent e) :
    SpinOutput.project e (Bg.spinGraphChart e z) = z := by
  apply Subtype.ext
  rw [SpinOutput.project_coe, Bg.spinProj, graph_height, Bg.spinGraphChart]
  abel

/-- On the closed tangent ball of radius one half the graph chart is three-Lipschitz. -/
theorem graph_lipschitz {n : ℕ} (e : Sph n) (u v : Bg.SpinTangent e)
    (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖Bg.spinGraphChart e u - Bg.spinGraphChart e v‖ ≤ 3 * ‖u - v‖ := by
  let q : Sph n := ⟨Bg.spinGraphChart e u, by
    rw [Metric.mem_sphere, dist_zero_right]; exact SpinOutput.norm_graph e u (by linarith)⟩
  let r : Sph n := ⟨Bg.spinGraphChart e v, by
    rw [Metric.mem_sphere, dist_zero_right]; exact SpinOutput.norm_graph e v (by linarith)⟩
  have hq : 1 / 2 ≤ inner ℝ (e : Amb n) (q : Amb n) := by
    change 1 / 2 ≤ inner ℝ (e : Amb n) (Bg.spinGraphChart e u)
    rw [graph_height]
    exact (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg u])).2
      (by nlinarith [norm_nonneg u])
  have hr : 1 / 2 ≤ inner ℝ (e : Amb n) (r : Amb n) := by
    change 1 / 2 ≤ inner ℝ (e : Amb n) (Bg.spinGraphChart e v)
    rw [graph_height]
    exact (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg v])).2
      (by nlinarith [norm_nonneg v])
  have h := Tools.chord_le_projected_chord (a := 1 / 2) (by norm_num) e q r hq hr
  rw [← SpinOutput.project_coe, ← SpinOutput.project_coe] at h
  change ‖Bg.spinGraphChart e u - Bg.spinGraphChart e v‖ ≤
    (1 + (1 / 2 : ℝ)⁻¹) * ‖(SpinOutput.project e (Bg.spinGraphChart e u) : Amb n) -
      (SpinOutput.project e (Bg.spinGraphChart e v) : Amb n)‖ at h
  rw [project_graph, project_graph] at h
  norm_num at h
  exact h

/-- Exact projection and reconstruction of a spin sufficiently close to the pole. -/
theorem copy_spin {n : ℕ} (e q : Sph n) {r : ℝ} (hr : r ≤ 1)
    (h : ‖(q : Amb n) - e‖ ≤ r) :
    ‖SpinOutput.project e q‖ ≤ r ∧ Bg.spinGraphChart e (SpinOutput.project e q) = q :=
  ⟨(project_le_chord e q).trans h, SpinOutput.graph_inverse e q
    (lt_of_lt_of_le (by norm_num) (Tools.inner_ge_half_of_chord e q (h.trans hr)))⟩

/-- Uniform Lipschitz bound for logarithms of positive heights. -/
theorem log_height_lipschitz {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have hd (t : ℝ) (ht : t ∈ Set.Ici (1 / 2 : ℝ)) :
      DifferentiableAt ℝ Real.log t := by
    change 1 / 2 ≤ t at ht
    exact (Real.hasDerivAt_log (by linarith)).differentiableAt
  have hnorm (t : ℝ) (ht : t ∈ Set.Ici (1 / 2 : ℝ)) :
      ‖deriv Real.log t‖ ≤ 2 := by
    change 1 / 2 ≤ t at ht
    rw [(Real.hasDerivAt_log (by linarith [ht])).deriv, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by linarith [ht]))]
    apply (inv_le_iff_one_le_mul₀ (by linarith [ht])).mpr
    linarith
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (1 / 2 : ℝ)).norm_image_sub_le_of_norm_deriv_le hd hnorm hb ha

/-- The area logarithm corresponding to a spin in a positive graph chart. -/
theorem area_log_eq {n : ℕ} (e q : Sph n) (z : Bg.SpinTangent e)
    (hz : ‖z‖ ≤ 1 / 2) (hq : Bg.spinGraphChart e z = q) :
    Real.log (1 - ‖z‖ ^ 2) = 2 * Real.log (inner ℝ (e : Amb n) (q : Amb n)) := by
  have hp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [← hq, graph_height, Real.log_sqrt hp.le]
  ring

/-- When the spin is the same in both charts, the area corrections differ by a
constant times the difference of their poles. -/
theorem area_log_compare {n : ℕ} (e e' q : Sph n) (z : Bg.SpinTangent e)
    (z' : Bg.SpinTangent e') (hz : ‖z‖ ≤ 1 / 2) (hz' : ‖z'‖ ≤ 1 / 2)
    (hq : Bg.spinGraphChart e z = q) (hq' : Bg.spinGraphChart e' z' = q) :
    |Real.log (1 - ‖z‖ ^ 2) - Real.log (1 - ‖z'‖ ^ 2)| ≤
      4 * ‖(e : Amb n) - e'‖ := by
  rw [area_log_eq e q z hz hq, area_log_eq e' q z' hz' hq', ← mul_sub, abs_mul]
  have hp : 1 / 2 ≤ inner ℝ (e : Amb n) (q : Amb n) := by
    rw [← hq, graph_height]
    exact (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg z])).2
      (by nlinarith [norm_nonneg z])
  have hp' : 1 / 2 ≤ inner ℝ (e' : Amb n) (q : Amb n) := by
    rw [← hq', graph_height]
    exact (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg z'])).2
      (by nlinarith [norm_nonneg z'])
  have h := log_height_lipschitz hp hp'
  rw [← inner_sub_left] at h
  have hi := abs_real_inner_le_norm ((e : Amb n) - e') (q : Amb n)
  rw [Tools.spin_norm, mul_one] at hi
  norm_num
  linarith

/-- The unit-spin configuration given by graph coordinates in their closed unit ball. -/
@[expose] noncomputable def graphConfig {X : Type*} {n : ℕ} (T : Config X n) (z : TangentCoords T)
    (hz : ∀ x, ‖z x‖ ≤ 1) : Config X n :=
  fun x => ⟨movingChart z x, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact SpinOutput.norm_graph (T x) (z x) (hz x)⟩

theorem graphConfig_coe {X : Type*} {n : ℕ} (T : Config X n) (z : TangentCoords T)
    (hz : ∀ x, ‖z x‖ ≤ 1) (x : X) :
    (graphConfig T z hz x : Amb n) = Bg.spinGraphChart (T x) (z x) := rfl

/-- Perturbing one graph coordinate changes only the corresponding spin. -/
theorem graphConfig_eq_off {X : Type*} {n : ℕ} (T : Config X n) {z z' : TangentCoords T}
    (hz : ∀ x, ‖z x‖ ≤ 1) (hz' : ∀ x, ‖z' x‖ ≤ 1) {y : X} (h : z y = z' y) :
    graphConfig T z hz y = graphConfig T z' hz' y := by
  apply Subtype.ext
  rw [graphConfig_coe, graphConfig_coe, h]

theorem W_graph_value {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (b : ℝ)
    (U : Config g.X n → ℝ) (V : Config g.Y n) (T : Config g.X n)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ 1) :
    g.W φ b U V z = U (graphConfig T z hz) + g.Wzero φ (graphConfig T z hz) V +
      (∑ x, Real.log (1 - ‖z x‖ ^ 2)) / (2 * b) := by
  unfold Grid.W
  rw [show movingChart z = fun x => (graphConfig T z hz x : Amb n) by rfl]
  rw [normalizedExtension_coe]

/-- The speed of a graph-coordinate line in the interior of the half-radius ball. -/
theorem graph_line_velocity {n : ℕ} (e : Sph n) (z v : Bg.SpinTangent e)
    (t : ℝ) (hz : ‖z + t • v‖ < 1 / 2) :
    HasDerivAt (fun s : ℝ => Bg.spinGraphChart e (z + s • v))
      (fderiv ℝ (Bg.spinGraphChart e) (z + t • v) v) t ∧
      ‖fderiv ℝ (Bg.spinGraphChart e) (z + t • v) v‖ ≤ 3 * ‖v‖ := by
  have hd := Tools.hasFDerivAt_graphPoint e 1 (z + t • v) (by
    simpa using (hz.trans (by norm_num : (1 / 2 : ℝ) < 1)))
  have hd' : HasFDerivAt (Bg.spinGraphChart e)
      (Tools.graphDifferential e 1 (z + t • v)) (z + t • v) := by
    convert hd using 1
    funext w
    simp [Bg.spinGraphChart, LiftFlatScore.graphPoint, LiftFlatScore.height]
  have hg : LipschitzOnWith 3 (Bg.spinGraphChart e)
      (Metric.closedBall 0 (1 / 2) : Set (Bg.SpinTangent e)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu w hw
    simp only [Metric.mem_closedBall, dist_zero_right] at hu hw
    simpa only [dist_eq_norm_sub, NNReal.coe_ofNat] using graph_lipschitz e u w hu hw
  have hnb : (Metric.closedBall 0 (1 / 2) : Set (Bg.SpinTangent e)) ∈ 𝓝 (z + t • v) :=
    Metric.closedBall_mem_nhds_of_mem (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hnorm : ‖fderiv ℝ (Bg.spinGraphChart e) (z + t • v)‖ ≤ 3 :=
    norm_fderiv_le_of_lipschitzOn ℝ hnb hg
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hf : DifferentiableAt ℝ (Bg.spinGraphChart e) (z + t • v) := hd'.differentiableAt
  have hfd : HasFDerivAt (Bg.spinGraphChart e)
      (fderiv ℝ (Bg.spinGraphChart e) (z + t • v)) (z + t • v) := hf.hasFDerivAt
  have hp := hfd.comp_hasDerivAt t hline
  refine ⟨hp, ?_⟩
  exact ((fderiv ℝ (Bg.spinGraphChart e) (z + t • v)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

end SigmaModel.CompactMinimumComparison
