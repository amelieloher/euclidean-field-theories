module

public import SigmaModel.Statements.Prob.Sphere
public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Proofs.Bg.Gauss.Sphere.SphereChart

/-! Hemisphere coordinates and their inverse for P2:L1839–1845 and L3866–3881. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.ProbSubstitution

noncomputable section

variable {I : Type*} {n : ℕ}

abbrev Frame (a : Config I n) := ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] Bg.SpinTangent (a i)

@[expose] def frame (a : Config I n) : Frame a := fun i =>
  let e := stdOrthonormalBasis ℝ (Bg.SpinTangent (a i))
  let h : Module.finrank ℝ (Bg.SpinTangent (a i)) = n - 1 := by
    have hne : (a i : Amb n) ≠ 0 := by
      intro h
      have hn : ‖(a i : Amb n)‖ = 1 := by simp
      simp [h] at hn
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (a i : Amb n))
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at h
    change 1 + Module.finrank ℝ (Bg.SpinTangent (a i)) = n at h
    omega
  (e.reindex (finCongr h)).repr.symm

@[expose] def hemi (a : Config I n) : Set (Config I n) :=
  {q | ∀ i, 0 < inner ℝ (a i : Amb n) (q i : Amb n)}

@[expose] def disk : Set (I → Amb (n-1)) := {z | ∀ i, ‖z i‖ < 1}

@[expose] def read {a : Config I n} (e : Frame a) (v : I → Amb n) : I → Amb (n-1) :=
  fun i => (e i).symm ((Bg.SpinTangent (a i)).orthogonalProjectionOnto (v i))

@[expose] def graph {a : Config I n} (e : Frame a) (z : I → Amb (n-1)) : I → Amb n :=
  fun i => Bg.spinGraphChart (a i) (e i (z i))

theorem measurableSet_hemi [Fintype I] (a : Config I n) : MeasurableSet (hemi a) := by
  classical
  have he : hemi a = ⋂ i : I, {q : Config I n | 0 < inner ℝ (a i : Amb n) (q i : Amb n)} := by
    ext q
    simp [hemi]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const
      ((continuous_const.inner (continuous_subtype_val.comp (continuous_apply i))).measurable)

theorem measurableSet_disk [Fintype I] : MeasurableSet (disk : Set (I → Amb (n-1))) := by
  classical
  have he : (disk : Set (I → Amb (n-1))) = ⋂ i : I, {z : I → Amb (n-1) | ‖z i‖ < 1} := by
    ext z
    simp [disk]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt ((continuous_apply i).norm.measurable) measurable_const

theorem continuous_read {a : Config I n} (e : Frame a) : Continuous (read e) := by
  apply continuous_pi
  intro i
  exact (e i).symm.continuous.comp
    (((Bg.SpinTangent (a i)).orthogonalProjectionOnto.continuous).comp (continuous_apply i))

theorem differentiableAt_read [Fintype I] {a : Config I n} (e : Frame a)
    (v : I → Amb n) : DifferentiableAt ℝ (read e) v := by
  apply differentiableAt_pi.mpr
  intro i
  exact (e i).symm.toContinuousLinearEquiv.differentiableAt.comp v
    (((Bg.SpinTangent (a i)).orthogonalProjectionOnto.differentiableAt).comp v
      (differentiableAt_apply i v))

theorem continuous_graph {a : Config I n} (e : Frame a) : Continuous (graph e) := by
  apply continuous_pi
  intro i
  exact (Bg.SphereGraphArea.continuous_spinGraphChart (a i)).comp
    ((e i).continuous.comp (continuous_apply i))

theorem differentiableAt_graph [Fintype I] {a : Config I n} (e : Frame a) {z : I → Amb (n-1)}
    (hz : z ∈ disk) : DifferentiableAt ℝ (graph e) z := by
  apply differentiableAt_pi.mpr
  intro i
  have he : DifferentiableAt ℝ (fun w : I → Amb (n-1) => e i (w i)) z :=
    (e i).toContinuousLinearEquiv.differentiableAt.comp z
      (differentiableAt_apply i z)
  have hh : 0 < 1 - ‖e i (z i)‖ ^ 2 := by
    rw [(e i).norm_map]
    have hi := hz i
    nlinarith [norm_nonneg (z i)]
  have hc : DifferentiableAt ℝ (fun _ : I → Amb (n-1) => (1 : ℝ)) z :=
    differentiableAt_const _
  have hn : DifferentiableAt ℝ (fun w : I → Amb (n-1) => ‖e i (w i)‖ ^ 2) z :=
    DifferentiableAt.norm_sq (𝕜 := ℝ) he
  have hs := (hc.sub hn).sqrt hh.ne'
  unfold graph Bg.spinGraphChart
  exact (hs.smul (differentiableAt_const _)).add
    ((Bg.SpinTangent (a i)).subtypeL.differentiableAt.comp z he)

private theorem projection_graph (a : Sph n) (v : Bg.SpinTangent a) :
    (Bg.SpinTangent a).orthogonalProjectionOnto (Bg.spinGraphChart a v) = v := by
  have hzero : (Bg.SpinTangent a).orthogonalProjectionOnto (a : Amb n) = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero _
  simp [Bg.spinGraphChart, hzero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem read_graph {a : Config I n} (e : Frame a) (z : I → Amb (n-1)) :
    read e (graph e z) = z := by
  funext i
  simp [read, graph, projection_graph]

private theorem projection_eq (a : Sph n) (v : Amb n) :
    (Bg.SpinTangent a).orthogonalProjectionOnto v = SpinOutput.project a v := by
  have hv : v = inner ℝ (a : Amb n) v • (a : Amb n) + (SpinOutput.project a v : Amb n) := by
    rw [SpinOutput.project_coe, Bg.spinProj]
    abel
  have hzero : (Bg.SpinTangent a).orthogonalProjectionOnto (a : Amb n) = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero _
  conv_lhs => rw [hv]
  simp [hzero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem graph_read {a : Config I n} (e : Frame a) {q : Config I n} (hq : q ∈ hemi a) :
    graph e (read e (Bg.ambientConfig q)) = Bg.ambientConfig q := by
  funext i
  simp only [graph, read, LinearIsometryEquiv.apply_symm_apply,
    projection_eq, Bg.ambientConfig]
  exact SpinOutput.graph_inverse (a i) (q i) (hq i)

private theorem inner_graph (a : Sph n) (v : Bg.SpinTangent a) :
    inner ℝ (a : Amb n) (Bg.spinGraphChart a v) = Real.sqrt (1 - ‖v‖ ^ 2) := by
  have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  simp [Bg.spinGraphChart, inner_add_right, real_inner_smul_right, ht]

theorem read_mem_disk {a : Config I n} (e : Frame a) {q : Config I n} (hq : q ∈ hemi a) :
    read e (Bg.ambientConfig q) ∈ disk := by
  intro i
  have h := congrFun (graph_read e hq) i
  have hp : 0 < inner ℝ (a i : Amb n) (q i : Amb n) := hq i
  change Bg.spinGraphChart (a i) (e i (read e (Bg.ambientConfig q) i)) = (q i : Amb n) at h
  rw [← h, inner_graph, (e i).norm_map, Real.sqrt_pos] at hp
  nlinarith [norm_nonneg (read e (Bg.ambientConfig q) i)]

@[expose] def point {a : Config I n} (e : Frame a) (z : I → Amb (n-1)) : Config I n :=
  fun i => if h : ‖z i‖ < 1 then
    ⟨graph e z i, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact SpinOutput.norm_graph (a i) _ (by simpa using h.le)⟩
  else a i

theorem ambient_point {a : Config I n} (e : Frame a) {z : I → Amb (n-1)} (hz : z ∈ disk) :
    Bg.ambientConfig (point e z) = graph e z := by
  funext i
  simp [point, Bg.ambientConfig, hz i]

theorem point_mem_hemi {a : Config I n} (e : Frame a) {z : I → Amb (n-1)} (hz : z ∈ disk) :
    point e z ∈ hemi a := by
  intro i
  change 0 < inner ℝ (a i : Amb n) (Bg.ambientConfig (point e z) i)
  rw [ambient_point e hz]
  simp only [graph, inner_graph, (e i).norm_map, Real.sqrt_pos]
  have hi := hz i
  nlinarith [norm_nonneg (z i)]

theorem point_read {a : Config I n} (e : Frame a) {q : Config I n} (hq : q ∈ hemi a) :
    point e (read e (Bg.ambientConfig q)) = q := by
  funext i
  apply Subtype.ext
  exact congrFun ((ambient_point e (read_mem_disk e hq)).trans (graph_read e hq)) i

theorem measurable_point [Fintype I] {a : Config I n} (e : Frame a) : Measurable (point e) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun z : I → Amb (n-1) =>
      if ‖z i‖ < 1 then graph e z i else (a i : Amb n)) :=
    Measurable.ite (measurableSet_lt ((continuous_apply i).norm.measurable) measurable_const)
      ((continuous_apply i).comp (continuous_graph e)).measurable measurable_const
  have he : (fun z => (point e z i : Amb n)) =
      (fun z => if ‖z i‖ < 1 then graph e z i else (a i : Amb n)) := by
    funext z
    by_cases hz : ‖z i‖ < 1 <;> simp [point, hz]
  exact (he.symm ▸ h).subtype_mk

end

end SigmaModel.ProbSubstitution
