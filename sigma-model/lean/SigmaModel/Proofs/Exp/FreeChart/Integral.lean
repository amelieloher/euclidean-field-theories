module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Bg.Gauss.Sphere.SphereChart
import SigmaModel.Proofs.Obs.Energy.BlockSites
import Mathlib.MeasureTheory.Integral.Prod

/-!
# FreeChartIntegral (L1421–L1425, L1494–L1499)

Split the product area law into fixed and free coordinates and use the
hemisphere area formula on the free sites in the graph coordinates of `StepOn.chartConfig`.
-/

public section

open MeasureTheory Set

namespace SigmaModel
namespace FreeChartIntegral

private theorem tangent_projection {n : ℕ} (T : Sph n) (z : Bg.SpinTangent T) :
    tang (T : Amb n) (z : Amb n) = z := by
  have hz : inner ℝ (T : Amb n) (z : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  simp [tang, hz]

private theorem chartSpin_tangent_val {n : ℕ} (T : Sph n) (z : Bg.SpinTangent T) :
    (chartSpin T (z : Amb n) : Amb n) =
      if ‖z‖ ≤ 1 then Bg.spinGraphChart T z else -(T : Amb n) := by
  have hn : ‖tang (T : Amb n) (z : Amb n)‖ = ‖z‖ :=
    congrArg norm (tangent_projection T z)
  by_cases hz : ‖z‖ ≤ 1
  · rw [chartSpin, dite_eq_left (hn ▸ hz), ite_eq_left hz]
    simp only [Bg.spinGraphChart, tangent_projection]
    rfl
  · rw [chartSpin, dite_eq_right (hn ▸ hz), ite_eq_right hz]
    rfl

private theorem measurable_chartSpin_tangent {n : ℕ} (T : Sph n) :
    Measurable (fun z : Bg.SpinTangent T => chartSpin T (z : Amb n)) := by
  have h : Measurable (fun z : Bg.SpinTangent T => (chartSpin T (z : Amb n) : Amb n)) := by
    simp only [chartSpin_tangent_val]
    exact (Bg.SphereGraphArea.continuous_spinGraphChart T).measurable.piecewise
      (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
  exact h.subtype_mk

private noncomputable def graphSiteMeasure {n : ℕ} (T : Sph n) :
    Measure (Bg.SpinTangent T) :=
  ((volume : Measure (Bg.SpinTangent T)).restrict (Metric.ball 0 1)).withDensity
    (fun z => ((volume : Measure (Amb n)).toSphere univ)⁻¹ *
      ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)

private theorem graphSiteMeasure_finite {n : ℕ} (T : Sph n) :
    IsFiniteMeasure (graphSiteMeasure T) := by
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  have h := Bg.SphereGraphArea.map_restrict_graph T
  change _ = (graphSiteMeasure T).map (Bg.spinGraphChart T) at h
  have hfin := measure_lt_top
    (((sphUnif n).restrict {q : Sph n | 0 < inner ℝ (T : Amb n) (q : Amb n)}).map
      (Subtype.val : Sph n → Amb n)) univ
  rw [h, Measure.map_apply (Bg.SphereGraphArea.continuous_spinGraphChart T).measurable
    MeasurableSet.univ, preimage_univ] at hfin
  exact ⟨hfin⟩

private theorem graph_measurePreserving {ι : Type} [Fintype ι] {n : ℕ} (T : ι → Sph n) :
    MeasurePreserving (fun (z : ∀ i, Bg.SpinTangent (T i)) i =>
      chartSpin (T i) (z i : Amb n)) (Measure.pi fun i => graphSiteMeasure (T i))
      ((productUnif ι n).restrict
        (univ.pi fun i => {q : Sph n | 0 < inner ℝ (T i : Amb n) (q : Amb n)})) := by
  let coeConfig (q : Config ι n) (i : ι) : Amb n := q i
  have hc : MeasurableEmbedding coeConfig :=
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).measurableEmbedding
      (fun q r h => funext fun i => Subtype.ext (congrFun h i))
  let (i : ι) : IsFiniteMeasure (graphSiteMeasure (T i)) := graphSiteMeasure_finite (T i)
  have hspin : Measurable (fun (z : ∀ i, Bg.SpinTangent (T i)) i =>
      chartSpin (T i) (z i : Amb n)) :=
    Measurable.of_eval fun i => (measurable_chartSpin_tangent (T i)).comp (measurable_pi_apply i)
  refine ⟨hspin, ?_⟩
  apply hc.map_injective
  rw [Measure.map_map hc.measurable hspin]
  refine (Measure.map_congr (Measure.ae_eq_pi (μ := fun i => graphSiteMeasure (T i))
    (f := fun i z => (chartSpin (T i) (z : Amb n) : Amb n))
    (f' := fun i => Bg.spinGraphChart (T i)) fun i => ?_)).trans
    (Bg.SphereGraphChart.proof n T).symm
  have hb : ∀ᵐ z ∂graphSiteMeasure (T i), z ∈ Metric.ball 0 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  filter_upwards [hb] with z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  exact (chartSpin_tangent_val (T i) z).trans (ite_eq_left hz'.le)

private theorem integral_graph {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]
    {n : ℕ} (T : ι → Sph n) (f : Config ι n → 𝕜)
    (hf : Measurable f) (hs : ∀ q, f q ≠ 0 → ∀ i, 0 < inner ℝ (T i : Amb n) (q i : Amb n)) :
    (∫ q, f q ∂productUnif ι n) =
      ∫ z : ∀ i, Bg.SpinTangent (T i), f (fun i => chartSpin (T i) (z i : Amb n))
        ∂Measure.pi (fun i => graphSiteMeasure (T i)) := by
  classical
  let H := univ.pi fun i => {q : Sph n | 0 < inner ℝ (T i : Amb n) (q : Amb n)}
  have hH : MeasurableSet H := MeasurableSet.univ_pi fun i =>
    measurableSet_lt measurable_const (continuous_const.inner continuous_subtype_val).measurable
  calc
    _ = ∫ q in H, f q ∂productUnif ι n := by
      rw [← integral_indicator hH]
      apply integral_congr_ae
      exact ae_of_all _ fun q => by
        by_cases hq : q ∈ H
        · rw [indicator_of_mem hq]
        · rw [indicator_of_notMem hq]
          by_contra! hfq
          exact hq (fun i _ => hs q hfq i)
    _ = _ := by
      have hp := graph_measurePreserving T
      rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq]

private theorem free_iff_not_fixed {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hT : X.T.IsCoarse X.g X.T') (m : Finset (Mark G G')) (x : G) :
    x ∈ X.free Finset.univ m ↔ x ∉ X.fixed Finset.univ m := by
  classical
  obtain ⟨⟨Y, k⟩, h⟩ := (ObsEnergy.blockSiteEquiv hg hT).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at h
  have hx : x ∈ X.sites Finset.univ := by
    apply Finset.mem_biUnion.mpr
    exact ⟨Y, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, k.property, h⟩⟩
  simp [StepOn.free, StepOn.fixed, hx]

private noncomputable def join {ι : Type} {n : ℕ} (S E : Finset ι)
    (hE : ∀ x, x ∈ E ↔ x ∉ S) : Config S n × Config E n ≃ᵐ Config ι n := by
  classical
  exact (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (Equiv.subtypeEquivRight hE))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Sph n) (fun x => x ∈ S)).symm

private theorem join_preserving {ι : Type} [Fintype ι] {n : ℕ} (S E : Finset ι)
    (hE : ∀ x, x ∈ E ↔ x ∉ S) :
    MeasurePreserving (join (n := n) S E hE)
      ((productUnif S n).prod (productUnif E n)) (productUnif ι n) := by
  classical
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  unfold join productUnif
  refine (MeasurePreserving.symm _
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => sphUnif n) (fun x => x ∈ S))).comp ?_
  convert (MeasurePreserving.id (Measure.pi fun _ : S => sphUnif n)).prod
    (measurePreserving_piCongrLeft (fun _ => sphUnif n) (Equiv.subtypeEquivRight hE)) using 1
  all_goals congr 3 <;> exact Subsingleton.elim _ _

open Classical in
private theorem join_apply {ι : Type} {n : ℕ} (S E : Finset ι)
    (hE : ∀ x, x ∈ E ↔ x ∉ S) (η : Config S n) (v : Config E n) (x : ι) :
    join S E hE (η, v) x = if hx : x ∈ S then η ⟨x, hx⟩ else v ⟨x, (hE x).mpr hx⟩ := by
  classical
  simp only [join, MeasurableEquiv.trans_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  split
  · rfl
  · exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
      (Equiv.subtypeEquivRight hE) v ⟨x, (hE x).mpr ‹x ∉ S›⟩

private theorem integral_join {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
    (S E : Finset ι) (hE : ∀ x, x ∈ E ↔ x ∉ S) {f : Config ι n → 𝕜}
    (hf : Integrable f (productUnif ι n)) :
    (∫ q, f q ∂productUnif ι n) =
      ∫ η, ∫ v, f (join S E hE (η, v)) ∂productUnif E n ∂productUnif S n := by
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  let : IsFiniteMeasure (productUnif S n) := by unfold productUnif; infer_instance
  let : IsFiniteMeasure (productUnif E n) := by unfold productUnif; infer_instance
  have hj := join_preserving (n := n) S E hE
  exact (hj.integral_comp' f).symm.trans
    (integral_prod _ ((hj.integrable_comp hf.aestronglyMeasurable).mpr hf))

private theorem continuous_freeAffineFactor {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) (V : Config G' n) :
    Continuous (fun q : Config G n => X.freeAffineFactor ⟨B, m, V, q⟩) := by
  have hq (x : G) : Continuous (fun q : Config G n => (q x : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply x)
  have hcoord (x : G) : Continuous (fun q => X.coord V q x) := by
    unfold StepOn.coord tang
    have hi : Continuous (fun q : Config G n => inner ℝ (X.parent V x : Amb n) (q x : Amb n)) :=
      continuous_const.inner (hq x)
    exact (hq x).sub (hi.smul continuous_const)
  have hcut (x : G) : Continuous (fun q => X.cutA (X.turnSq V q x)) := by
    unfold StepOn.cutA Bg.descendingCutoff StepOn.turnSq
    exact continuous_const.sub (Real.smoothTransition.continuous.comp
      (((((hq x).sub continuous_const).norm.pow 2).sub continuous_const).div_const _))
  have ha (h : RowOf G ⊕ G') : Continuous (fun q : Config G n =>
      X.affineAt ⟨B, m, V, q⟩ (X.coord V q) h) := by
    unfold StepOn.affineAt StepOn.affine
    change Continuous (fun q =>
      (∑ x ∈ X.free B m, X.rowK h x • X.coord V q x) +
        (X.phys B (X.parent V) V h +
          ∑ x ∈ X.fixed B m, (X.rowK h x * X.cutA (X.turnSq V q x)) • X.coord V q x))
    apply Continuous.add
    · exact continuous_finsetSum _ fun x _ => (hcoord x).const_smul (X.rowK h x)
    · exact continuous_const.add (continuous_finsetSum _ fun x _ =>
        ((hcut x).const_mul (X.rowK h x)).smul (hcoord x))
  unfold StepOn.freeAffineFactor
  apply RCLike.continuous_ofReal.comp
  apply Real.continuous_exp.comp
  exact continuous_const.mul
    (continuous_finsetSum (X.rows B m) fun h _ => (ha h).norm.pow 2)

private theorem inner_pos_of_chord {n : ℕ} (T q : Sph n)
    (h : ‖(q : Amb n) - T‖ ^ 2 < 1) : 0 < inner ℝ (T : Amb n) (q : Amb n) := by
  rw [norm_sub_sq_real, real_inner_comm (T : Amb n) (q : Amb n)] at h
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  have hT : ‖(T : Amb n)‖ = 1 := by simp
  rw [hq, hT] at h
  linarith

private theorem step_integral {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hT : X.T.IsCoarse X.g X.T') (m : Finset (Mark G G'))
    (V : Config G' n) (Φ : Config G n → 𝕜) (hΦ : Measurable Φ)
    (hbound : ∃ C, ∀ q, ‖Φ q‖ ≤ C)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ x ∈ X.free Finset.univ m, X.turnSq V q x < 1) :
    let B : Finset G' := Finset.univ
    let f := fun q : Config G n => Φ q * X.freeAffineFactor ⟨B, m, V, q⟩
    (∫ q, f q ∂productUnif G n) =
      ∫ η, ∫ ξ, f (X.chartConfig B m V η ξ)
        ∂X.chartMeasure B m V ∂productUnif (X.fixed B m) n := by
  classical
  intro B f
  let S := X.fixed B m
  let E := X.free B m
  let hE (x : G) : x ∈ E ↔ x ∉ S := free_iff_not_fixed X hg hT m x
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif; infer_instance
  have ha := continuous_freeAffineFactor X B m V
  have hf : Measurable f := hΦ.mul ha.measurable
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  have hfi : Integrable f (productUnif G n) := by
    refine Integrable.of_bound hf.aestronglyMeasurable (C * D) (ae_of_all _ fun q => ?_)
    change ‖Φ q * X.freeAffineFactor ⟨B, m, V, q⟩‖ ≤ C * D
    rw [norm_mul]
    exact mul_le_mul (hC q) (hD q (mem_univ q)) (norm_nonneg _) ((norm_nonneg _).trans (hC q))
  rw [integral_join S E hE hfi]
  apply integral_congr_ae
  refine ae_of_all _ fun η => ?_
  have hs (v : Config E n) (hv : f (join S E hE (η, v)) ≠ 0) (x : E) :
      0 < inner ℝ (X.parent V x : Amb n) (v x : Amb n) := by
    have hvΦ : Φ (join S E hE (η, v)) ≠ 0 := fun h => hv (by simp [f, h])
    have hc := hcap _ hvΦ x x.property
    have hx : join S E hE (η, v) x = v x := by
      rw [join_apply, dite_eq_right ((hE x).mp x.property)]
    exact inner_pos_of_chord _ _ (by simpa only [StepOn.turnSq, hx] using hc)
  have hj : Measurable (fun v : Config E n => f (join S E hE (η, v))) :=
    hf.comp ((join S E hE).measurable.comp (measurable_const.prodMk measurable_id))
  change (∫ v, f (join S E hE (η, v)) ∂productUnif E n) = _
  rw [integral_graph (fun x : E => X.parent V x) _ hj hs]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => congrArg f (funext fun x => ?_)
  by_cases hx : x ∈ E
  · rw [join_apply, dite_eq_right ((hE x).mp hx)]
    rw [StepOn.chartConfig, dite_eq_left (show x ∈ X.free B m from hx)]
  · have hxS : x ∈ S := by
      by_contra h
      exact hx ((hE x).mpr h)
    rw [join_apply, dite_eq_left hxS]
    rw [StepOn.chartConfig, dite_eq_right (show x ∉ X.free B m from hx),
      StepOn.withFixed, dite_eq_left (show x ∈ X.fixed B m from hxS)]

end FreeChartIntegral

theorem FreeChartIntegral.proof : FreeChartIntegral.Stmt := by
  intro n Cl _ _
  refine ⟨0, 0, 0, ?_⟩
  intro L _ σ a
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ => ⟨1, le_rfl, fun P _ => ?_⟩⟩⟩
  refine ⟨0, ?_⟩
  intro H _ k _ X₀ h₀ 𝕜 _ G G' _ _ X r δ κ hX hR _ _ m V Φ
    B f pullback gaussian hΦ hbound _ hcap
  obtain ⟨ε, kernel, cov, _, hkernel, _⟩ := h₀.kernels
  have hg : X.g.IsLawful := by
    rw [hX]
    exact hkernel.grid.lawful
  exact FreeChartIntegral.step_integral X hg hR.coarse m V Φ hΦ hbound hcap

end SigmaModel
