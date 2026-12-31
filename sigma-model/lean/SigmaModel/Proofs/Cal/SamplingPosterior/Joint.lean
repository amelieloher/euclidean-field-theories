module

public import SigmaModel.Proofs.Cal.SamplingPosterior.Stages

/-!
# Terminal posterior under the product draw, P2:L4604

The conditional side and face seed laws are joined at their owning vertex.
Their boundary parameters, observed samples and corner spin are read locally.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalSamplingPosterior

open Cal

variable {R K n : ℕ} [NeZero (R/K)] (D : Data R K n)

omit [NeZero (R/K)] in
private theorem measurable_readSide (y : Grid R K) :
    Measurable (fun q : Field R n => readSide q y) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

omit [NeZero (R/K)] in
private theorem measurable_readSideBd (y : Grid R K) :
    Measurable (fun q : Field R n => readSideBd q y) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

omit [NeZero (R/K)] in
private theorem measurable_readFace (y : Grid R K) :
    Measurable (fun q : Field R n => readFace q y) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [NeZero (R/K)] in
theorem measurable_readFaceBd (y : Grid R K) :
    Measurable (fun q : Field R n => readFaceBd q y) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private noncomputable def Data.localSide (y : Grid R K) : Kernel (Field R n) SideSeed :=
  (D.sideGraph y).condKernel.comap (fun q => (readSideBd q y,readSide q y))
    ((measurable_readSideBd y).prodMk (measurable_readSide y))

private noncomputable def Data.localFace (y : Grid R K) : Kernel (Field R n) unitInterval :=
  (D.faceGraph y).condKernel.comap (fun q => (readFaceBd q y,readFace q y))
    ((measurable_readFaceBd y).prodMk (measurable_readFace y))

private instance (y : Grid R K) : IsMarkovKernel (D.localSide y) := by
  unfold Data.localSide
  infer_instance

private instance (y : Grid R K) : IsMarkovKernel (D.localFace y) := by
  unfold Data.localFace
  infer_instance

/-- The posterior at a single vertex, defined on every spin field. -/
noncomputable def Data.vertexPosterior (y : Grid R K) : Kernel (Field R n) (Vertex n) :=
  let draw := (D.localSide y).prod (D.localFace y)
  let corner := Kernel.deterministic (fun q : Field R n => q (spinSite R K y))
    (measurable_pi_apply _)
  (corner.prod draw).map (fun z => (z.1,joinSeed z.2))

instance (y : Grid R K) : IsMarkovKernel (D.vertexPosterior y) := by
  unfold Data.vertexPosterior
  exact Kernel.IsMarkovKernel.map _
    (measurable_fst.prodMk (measurable_joinSeed.comp measurable_snd))

omit [NeZero (R/K)] in
private theorem Data.vertexPosterior_apply (y : Grid R K) (q : Field R n) :
    D.vertexPosterior y q = ((D.localSide y q).prod (D.localFace y q)).map
      (fun z => (q (spinSite R K y),joinSeed z)) := by
  have hm : Measurable (fun z : Sph n × (SideSeed × unitInterval) => (z.1,joinSeed z.2)) :=
    measurable_fst.prodMk (measurable_joinSeed.comp measurable_snd)
  unfold Data.vertexPosterior
  dsimp only
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.prod_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

/-- The product of the local vertex posteriors. -/
noncomputable def Data.posterior : Kernel (Field R n) (Vertices R K n) :=
  piMarkov D.vertexPosterior

instance : IsMarkovKernel D.posterior := by unfold Data.posterior; infer_instance

theorem Data.posterior_apply (q : Field R n) :
    D.posterior q = Measure.pi (fun y => D.vertexPosterior y q) :=
  piMarkov_apply _ _

omit [NeZero (R/K)] in
theorem Data.vertexPosterior_local (y : Grid R K) {q q' : Field R n}
    (h : Set.EqOn q q' (incident (R := R) (K := K) y)) :
    D.vertexPosterior y q = D.vertexPosterior y q' := by
  have hsb : readSideBd q y = readSideBd q' y :=
    by
      funext i z
      exact h (sideSite_mem_incident y i (Nat.le_of_lt_succ z.val.1.isLt))
  have hsd : readSide q y = readSide q' y :=
    by
      funext i z
      exact h (sideSite_mem_incident y i (Nat.le_of_lt_succ z.1.isLt))
  have hfb : readFaceBd q y = readFaceBd q' y :=
    funext fun z => h (cellSite_mem_incident y z.val)
  have hfd : readFace q y = readFace q' y :=
    funext fun z => h (cellSite_mem_incident y (z.1.castSucc,z.2.castSucc))
  simp only [D.vertexPosterior_apply, Data.localSide, Data.localFace, Kernel.comap_apply,
    hsb, hsd, hfb, hfd, h (spinSite_mem_incident y)]

private theorem Data.posterior_pack (c : Corners R K n) (u : SideSeeds R K)
    (v : FaceSeeds R K) :
    D.posterior (output D.samplers (pack c (u,v))) =
      ((D.sidePost c (D.sides c u)).prod (D.facePost c (D.sides c u,D.faces c (D.sides c u,v)))).map
        (pack c) := by
  let q := output D.samplers (pack c (u,v))
  let a := D.sides c u
  let b := D.faces c (a,v)
  let μ (y : Grid R K) := (D.sideGraph y).condKernel (sideParam c y,a y)
  let ν (y : Grid R K) := (D.faceGraph y).condKernel (faceParam c a y,b y)
  change D.posterior q = ((Measure.pi μ).prod (Measure.pi ν)).map (pack c)
  rw [map_pack c μ ν, D.posterior_apply]
  apply congrArg Measure.pi
  funext y
  have hs : D.localSide y q = μ y := by
    dsimp only [Data.localSide, q, μ, Kernel.comap_apply]
    rw [readSideBd_output D.mesh D.grid D.valid, readSide_output D.mesh D.grid D.valid,
      sideBoundary_pack, D.sideOutput_pack]
  have hf : D.localFace y q = ν y := by
    dsimp only [Data.localFace, q, ν, Kernel.comap_apply]
    rw [readFaceBd_output D.mesh D.grid D.valid, readFace_output D.mesh_pos,
      D.faceBoundary_pack, D.faceOutput_pack]
  have hc : q (spinSite R K y) = c y := output_corner D.mesh D.valid _ _
  rw [D.vertexPosterior_apply, hs, hf, hc]

variable [IsProbabilityMeasure (sphUnif n)]

private theorem lintegral_pack {g : Vertices R K n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, g ω ∂vertexProduct R K n) =
      ∫⁻ c, ∫⁻ u, ∫⁻ v, g (pack c (u,v)) ∂Measure.pi (fun _ => volume)
        ∂Measure.pi (fun _ => sideUniform) ∂productUnif (Grid R K) n := by
  have : IsProbabilityMeasure (productUnif (Grid R K) n) := by
    unfold productUnif
    infer_instance
  rw [← vertexProduct_pack, lintegral_map hg measurable_pack]
  have hm : Measurable (fun z : Corners R K n × (SideSeeds R K × FaceSeeds R K) =>
      g (pack z.1 z.2)) := hg.comp measurable_pack
  rw [lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun c =>
    lintegral_prod _ (hm.comp (measurable_prodMk_left (x := c))).aemeasurable

variable [NeZero R]

private theorem Data.lintegral_posterior (hout : Measurable (output D.samplers :
    Vertices R K n → Field R n)) {g : Field R n × Vertices R K n → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ ω, g (output D.samplers ω,ω) ∂vertexProduct R K n) =
      ∫⁻ ω, ∫⁻ ω', g (output D.samplers ω,ω') ∂D.posterior (output D.samplers ω)
        ∂vertexProduct R K n := by
  have h₁ : Measurable (fun ω => g (output D.samplers ω,ω)) :=
    hg.comp (hout.prodMk measurable_id)
  have h₂ : Measurable (fun ω => ∫⁻ ω', g (output D.samplers ω,ω')
      ∂D.posterior (output D.samplers ω)) :=
    (hg.lintegral_kernel_prod_right' (κ := D.posterior)).comp hout
  rw [lintegral_pack h₁, lintegral_pack h₂]
  apply lintegral_congr fun c => ?_
  let g' (z : (SideValues R K n × FaceValues R K n) × (SideSeeds R K × FaceSeeds R K)) :=
    g (paint D.mesh_pos z.1.2,pack c z.2)
  have hm : Measurable g' :=
    hg.comp (((measurable_paint D.mesh_pos).comp measurable_fst.snd).prodMk
      ((measurable_pack.comp (measurable_const.prodMk measurable_id)).comp measurable_snd))
  calc
    _ = ∫⁻ u, ∫⁻ v, g' ((D.sides c u,D.faces c (D.sides c u,v)),(u,v))
        ∂Measure.pi (fun _ => volume) ∂Measure.pi (fun _ => sideUniform) := by
      exact lintegral_congr fun u => lintegral_congr fun v => by
        rw [D.output_pack]
    _ = ∫⁻ u, ∫⁻ v, ∫⁻ u', ∫⁻ v',
        g' ((D.sides c u,D.faces c (D.sides c u,v)),(u',v'))
          ∂D.facePost c (D.sides c u,D.faces c (D.sides c u,v)) ∂D.sidePost c (D.sides c u)
          ∂Measure.pi (fun _ => volume) ∂Measure.pi (fun _ => sideUniform) :=
      lintegral_redraw_two_stage (D.measurable_faces c) (D.redraw_sides c) (D.redraw_faces c) hm
    _ = _ := by
      apply lintegral_congr fun u => lintegral_congr fun v => ?_
      rw [D.posterior_pack]
      have hm' : Measurable (fun z => g (output D.samplers (pack c (u,v)),pack c z)) :=
        hg.comp (measurable_const.prodMk
          (measurable_pack.comp (measurable_const.prodMk measurable_id)))
      have hpack : Measurable (pack c) :=
        measurable_pack.comp measurable_prodMk_left
      have hsection : Measurable (fun ω' => g (output D.samplers (pack c (u,v)),ω')) :=
        hg.comp measurable_prodMk_left
      rw [lintegral_map hsection hpack, lintegral_prod _ hm'.aemeasurable, D.output_pack]

/-- The joint law of the terminal spin field and product vertex draws. -/
theorem Data.product_disintegration (hout : Measurable (output D.samplers :
    Vertices R K n → Field R n)) :
    (vertexProduct R K n).map (fun ω => (output D.samplers ω,ω)) =
      (vertexProduct R K n).map (output D.samplers) ⊗ₘ D.posterior := by
  have : IsProbabilityMeasure (vertexProduct R K n) := by
    unfold vertexProduct
    infer_instance
  have : IsProbabilityMeasure ((vertexProduct R K n).map (output D.samplers)) :=
    ⟨by rw [Measure.map_apply hout MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  ext s hs
  let g : Field R n × Vertices R K n → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  have hm : Measurable (fun ω => (output D.samplers ω,ω)) := hout.prodMk measurable_id
  have h₁ := lintegral_map hg hm (μ := vertexProduct R K n)
  have h₂ := lintegral_map (hg.lintegral_kernel_prod_right' (κ := D.posterior)) hout
    (μ := vertexProduct R K n)
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ z, g z ∂_) = ∫⁻ z, g z ∂_
  rw [h₁, Measure.lintegral_compProd hg, h₂]
  exact D.lintegral_posterior hout hg

end SigmaModel.CalSamplingPosterior
