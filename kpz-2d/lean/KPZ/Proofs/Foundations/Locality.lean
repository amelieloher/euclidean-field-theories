module

public import KPZ.Proofs.Foundations.Locality.Bridge
public import KPZ.Statements.Foundations.Products
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Locality of tube and disk masses

Integrating the regional bridge weight gives locality of tube masses
(Definition 8.1). The disk mass uses a single version measurable jointly
in the centre, endpoints and slab noise (Step 1 of the proof of Proposition 9.17). At a fixed
centre its section agrees with a version using noise in the enlarged disk.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private theorem measurable_bridge_integral {U Ω : Type*} [MeasurableSpace U] [MeasurableSpace Ω]
    {ends : U → Plane × Plane} (he : Measurable ends) (s t : ℝ)
    {F : (U × Ω) × Path → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun q : U × Ω => ∫⁻ X, F (q, X) ∂bridge s t (ends q.1).1 (ends q.1).2 := by
  let κ : Kernel (U × Ω) Path := (bridgeKernel s t).comap (fun q : U × Ω => ends q.1) (he.comp measurable_fst)
  have h := hF.lintegral_kernel_prod_right' (κ := κ)
  simpa only [κ, Kernel.comap_apply, Measurability.bridgeKernel_apply] using h

/-- Tube masses have regional versions for every Markov endpoint law. -/
theorem locality : Locality.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ I hI s t hst B hB
  obtain ⟨G, hG, _, hEq⟩ :=
    bridgeWeightLocality η d v l hd hv hdl Ω P ξ hξ I hI s t hst B hB
  refine ⟨fun q => ∫⁻ X, G (X, q.2) ∂bridge s t q.1.1 q.1.2, ?_, ?_⟩
  · let : MeasurableSpace Ω := noiseSigma ξ
      {p : ℝ × Plane | p.1 ∈ I ∩ Icc s t ∧ ∃ b ∈ B p.1, torusNorm l (p.2 - b) ≤ d / 8}
    exact measurable_bridge_integral measurable_id s t
      (hG.comp (measurable_snd.prodMk measurable_fst.snd))
  · intro ν hν
    filter_upwards [hEq ν hν] with ω hω
    unfold tubeMass
    exact lintegral_congr_ae (hω.mono fun _ hz => lintegral_congr_ae (hz.mono fun _ h => h.symm))

private theorem measurableSet_disk_paths (J : Set ℝ) (a : ℝ) :
    MeasurableSet {q : Plane × Path | ∀ r ∈ J, q.2 r ∈ Metric.closedBall q.1 a} := by
  apply IsClosed.measurableSet
  have heq : {q : Plane × Path | ∀ r ∈ J, q.2 r ∈ Metric.closedBall q.1 a} =
      ⋂ r ∈ J, {q : Plane × Path | dist (q.2 r) q.1 ≤ a} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, Metric.mem_closedBall]
  rw [heq]
  exact isClosed_biInter fun r _ =>
    isClosed_le (((continuous_eval_const r).comp continuous_snd).dist continuous_fst)
      continuous_const

private theorem ae_of_kernel_map {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {P : Measure Ω} (ν : Kernel Ω U) {f : U → V} (hf : Measurable f)
    {Q : Ω → V → Prop} (h : ∀ᵐ ω ∂P, ∀ᵐ v ∂ν.map f ω, Q ω v) :
    ∀ᵐ ω ∂P, ∀ᵐ u ∂ν ω, Q ω (f u) := by
  filter_upwards [h] with ω hω
  rw [Kernel.map_apply _ hf] at hω
  exact ae_of_ae_map hf.aemeasurable hω

private theorem disk_region_subset {l : ℝ≥0∞} (J : Set ℝ) (c : Plane) (a d : ℝ) :
    {p : ℝ × Plane | p.1 ∈ J ∧ ∃ b ∈ Metric.closedBall c a, torusNorm l (p.2 - b) ≤ d / 8} ⊆
      {p : ℝ × Plane | p.1 ∈ J ∧ torusNorm l (p.2 - c) ≤ a + d / 8} := by
  rintro p ⟨hp, b, hb, hy⟩
  refine ⟨hp, ?_⟩
  have hdist : dist (p.2 - c) (p.2 - b) = dist b c := by
    simp only [dist_eq_norm]
    congr 1
    abel
  calc
    torusNorm l (p.2 - c) ≤ torusNorm l (p.2 - b) + dist (p.2 - c) (p.2 - b) :=
      Metric.infDist_le_infDist_add_dist
    _ ≤ d / 8 + a := by
      rw [hdist]
      exact add_le_add hy (Metric.mem_closedBall.mp hb)
    _ = a + d / 8 := add_comm _ _

/-- One slab-measurable version works for jointly random disk centres and endpoints. -/
theorem diskMassLocality : DiskMassLocality.Stmt := by
  classical
  intro η d v l hd hv hdl Ω _ P _ ξ hξ I hI s t hst a J m
  obtain ⟨G, hG, _, hEq⟩ := bridgeWeightLocality η d v l hd hv hdl Ω P ξ hξ I hI s t hst
    (fun _ => univ) (fun _ => isClosed_univ)
  let T (c : Plane) := {X : Path | ∀ r ∈ J, X r ∈ Metric.closedBall c a}
  let g (q : (Plane × (Plane × Plane)) × Ω) :=
    ∫⁻ X, (T q.1.1).indicator (fun Y => G (Y, q.2)) X ∂bridge s t q.1.2.1 q.1.2.2
  have hmain (ν : Kernel Ω (Plane × (Plane × Plane))) (hν : IsMarkovKernel ν) :
      ∀ᵐ ω ∂P, ∀ᵐ u ∂ν ω, g (u, ω) = m u ω := by
    have h := hEq (ν.map Prod.snd) (Kernel.IsMarkovKernel.map ν measurable_snd)
    have h' := ae_of_kernel_map ν measurable_snd h
    filter_upwards [h'] with ω hω
    filter_upwards [hω] with u hu
    apply lintegral_congr_ae
    filter_upwards [hu] with X hX
    change (T u.1).indicator (fun Y => G (Y, ω)) X =
      (T u.1).indicator (fun Y => ENNReal.ofReal (weight η d v ξ J Y ω)) X
    by_cases hmem : X ∈ T u.1
    · simpa only [indicator_of_mem hmem, mem_univ, implies_true, ofPred_true, indicator_univ] using hX
    · simp only [indicator_of_notMem hmem]
  refine ⟨g, ?_, hmain, fun c => ?_⟩
  · have hG' : Measurable[(inferInstance : MeasurableSpace Path).prod (noiseSigma ξ (J ×ˢ univ))] G :=
      hG.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Regional.noiseSigma_mono
        (fun _ hp => ⟨hp.1, mem_univ _⟩)))) le_rfl
    let : MeasurableSpace Ω := noiseSigma ξ (J ×ˢ univ)
    let F (p : ((Plane × (Plane × Plane)) × Ω) × Path) :=
      {q | q.2 ∈ T q.1.1.1}.indicator (fun q => G (q.2, q.1.2)) p
    have hF : Measurable F :=
      (hG'.comp (measurable_snd.prodMk measurable_fst.snd)).indicator
        ((measurable_fst.fst.fst.prodMk measurable_snd) (measurableSet_disk_paths J a))
    exact measurable_bridge_integral measurable_snd s t hF
  · obtain ⟨Gc, hGc, _, hE⟩ := bridgeWeightLocality η d v l hd hv hdl Ω P ξ hξ I hI s t hst
      (fun _ => Metric.closedBall c a) (fun _ => Metric.isClosed_closedBall)
    let gc (q : (Plane × Plane) × Ω) := ∫⁻ X, Gc (X, q.2) ∂bridge s t q.1.1 q.1.2
    refine ⟨gc, ?_, fun ν hν => ?_⟩
    · have hGc' := hGc.mono
        (sup_le_sup le_rfl (MeasurableSpace.comap_mono
          (Regional.noiseSigma_mono (ξ := ξ) (disk_region_subset J c a d)))) le_rfl
      let : MeasurableSpace Ω := noiseSigma ξ
        {p : ℝ × Plane | p.1 ∈ J ∧ torusNorm l (p.2 - c) ≤ a + d / 8}
      exact measurable_bridge_integral measurable_id s t
        (hGc'.comp (measurable_snd.prodMk measurable_fst.snd))
    · have hmap := hmain (ν.map (Prod.mk c))
        (Kernel.IsMarkovKernel.map ν measurable_prodMk_left)
      have h := ae_of_kernel_map ν measurable_prodMk_left hmap
      filter_upwards [h, hE ν hν] with ω hω hω'
      filter_upwards [hω, hω'] with z hz hz'
      exact hz.trans (lintegral_congr_ae hz').symm

end KPZ.Foundations
