module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Locally bounded holomorphic limits (L7030–L7037)

Cauchy's estimate gives equicontinuity on smaller disks, so pointwise convergence
of uniformly bounded holomorphic maps gives locally uniform convergence.
-/

public section

namespace SigmaModel.HolomorphicJets

open Filter Set Metric
open scoped Topology

theorem cauchy_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set ℂ} {g : ℂ → W} {x : ℂ} {R B : ℝ}
    (hR : 0 < R) (hU : closedBall x R ⊆ U)
    (hg : DifferentiableOn ℂ g U) (hb : ∀ z ∈ U, ‖g z‖ ≤ B) :
    ‖fderiv ℂ g x‖ ≤ B / R := by
  rw [← norm_deriv_eq_norm_fderiv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
  · exact (hg.mono ((closure_ball x hR.ne').trans_subset hU)).diffContOnCl
  · intro z hz
    exact hb z (hU (sphere_subset_closedBall hz))

theorem bounded_holomorphic_limit {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set ℂ} {F : ι → ℂ → W} {f : ℂ → W} {l : Filter ι} (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) {B : ℝ}
    (hb : ∀ i z, z ∈ U → ‖F i z‖ ≤ B)
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε a ha
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  let D := closedBall a (R / 3)
  have hD : D ⊆ U := (closedBall_subset_ball (by linarith)).trans hsub
  have hdisc (x : D) : closedBall (x : ℂ) (R / 3) ⊆ U := by
    intro y hy
    apply hsub
    rw [mem_ball]
    have h1 := mem_closedBall.mp hy
    have h2 := mem_closedBall.mp x.property
    linarith [dist_triangle y (x : ℂ) a]
  have hLip (i : ι) (x y : D) :
      dist (F i x) (F i y) ≤ (B / (R / 3)) * dist x y := by
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    apply (convex_closedBall a (R / 3)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (fun z hz => (hF i).differentiableAt (hU.mem_nhds (hD hz)))
      (fun z hz => cauchy_bound (by positivity) (hdisc ⟨z,hz⟩) (hF i) (hb i))
      y.property x.property
  let F' (i : ι) (x : D) := F i x
  let f' (x : D) := f x
  have hEq : Equicontinuous F' := Metric.equicontinuous_of_continuity_modulus
    (fun t => (B / (R / 3)) * t)
    (by
      have hc : Continuous (fun t : ℝ => (B / (R / 3)) * t) :=
        continuous_const.mul continuous_id
      simpa only [mul_zero] using (hc.continuousAt (x := 0)).tendsto)
    F' (fun x y i => hLip i x y)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall a (R / 3))
  have hpt : Tendsto F' l (𝓝 f') := tendsto_pi_nhds.mpr fun x => ht x (hD x.property)
  have huni := UniformFun.tendsto_iff_tendstoUniformly.mp
    ((hEq.tendsto_uniformFun_iff_pi l f').mpr hpt)
  refine ⟨D, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a (by positivity)), ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp huni ε hε] with i hi y hy
  exact hi ⟨y,hy⟩

end SigmaModel.HolomorphicJets
