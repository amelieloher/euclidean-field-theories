module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
import Mathlib.MeasureTheory.Function.L2Space
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Sanity
import KPZ.Proofs.Common.ClippedLog
import KPZ.Proofs.Common.HeightMoments

/-! # The spatially local approximation of a future height

The restricted mass in the proof of Lemma 8.12 is read from the noise
near the terminal centre. The sampled path controls its lost fraction.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Foundations

section Mass

variable {η : Mollifier} {l : ℝ≥0∞} {d v t b : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

public theorem future_mass_eq_exp (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (ht : 0 < t) (hb : 0 < b) (y : Plane) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      (∫⁻ x, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)
        ∂bridge 0 (t + b) x y ∂maximiser (t + b) h y) =
      ENNReal.ofReal (Real.exp (smoothedHeight b (flow η d v ξ 0 t h ω) y -
        smoothedHeight (t + b) h y)) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hf := flowMass η d v l hd hv hdl hlt Ω P ξ hξ 0 t b ht hb y
  have hp := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1
  filter_upwards [hf, hp] with ω hf hp
  intro h hh
  let g := flow η d v ξ 0 t h ω
  have hbg := (heightBasics l hl hlt).2.2.2.2.1 g (hp h hh).1
  let : IsProbabilityMeasure (maximiser b g y) :=
    (smoothedHeightCalculus g hbg.1 b hb).1 y
  simpa only [g, Pi.one_apply, sub_zero, one_mul, lintegral_one, measure_univ, mul_one] using
    (hf h hh 1 measurable_const).symm

end Mass

private theorem noiseSigma_pullback_le {l : ℝ≥0∞} {E Ω : Type}
    {ξ : NoiseSpace l → Ω → ℝ} (f : E → Ω) (S : Set (ℝ × Plane)) :
    noiseSigma (fun h ω => ξ h (f ω)) S ≤ (noiseSigma ξ S).comap f := by
  refine iSup₂_le fun h hs => ?_
  rintro _ ⟨B, hB, rfl⟩
  have hh : Measurable[noiseSigma ξ S] (ξ h) :=
    Measurable.of_comap_le (le_iSup_of_le h (le_iSup_of_le hs le_rfl))
  exact ⟨ξ h ⁻¹' B, hh hB, rfl⟩

private theorem discard_dummy_coordinate {U E Ω : Type} [MeasurableSpace U] [MeasurableSpace Ω]
    {m : MeasurableSpace (E × Ω)} (hm : m ≤ MeasurableSpace.comap Prod.snd inferInstance)
    {g : U × (E × Ω) → ℝ≥0∞} (hg : Measurable[(inferInstance : MeasurableSpace U).prod m] g)
    (e₀ : E) :
    Measurable (fun p : U × Ω => g (p.1, e₀, p.2)) ∧ ∀ u e ω, g (u, e, ω) = g (u, e₀, ω) := by
  have hh := hg.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hm)) le_rfl
  change Measurable[(inferInstance : MeasurableSpace U).prod
    (MeasurableSpace.comap (Prod.snd : E × Ω → Ω) inferInstance)] g at hh
  have hsection : Measurable[(inferInstance : MeasurableSpace (U × Ω)),
      (inferInstance : MeasurableSpace U).prod
        (MeasurableSpace.comap (Prod.snd : E × Ω → Ω) inferInstance)]
      (fun p : U × Ω => (p.1, e₀, p.2)) := by
    refine measurable_fst.prodMk (Measurable.of_comap_le ?_)
    rw [MeasurableSpace.comap_comp]
    exact measurable_snd.comap_le
  refine ⟨hh.comp hsection, fun u e ω => ?_⟩
  let s : Set (U × (E × Ω)) := g ⁻¹' {g (u, e₀, ω)}
  have hs := hh (measurableSet_singleton (g (u, e₀, ω)))
  change MeasurableSet[(inferInstance : MeasurableSpace U).prod
    (MeasurableSpace.comap (Prod.snd : E × Ω → Ω) inferInstance)] s at hs
  rw [← MeasurableSpace.comap_id (m := (inferInstance : MeasurableSpace U)),
    ← MeasurableSpace.comap_prodMap] at hs
  obtain ⟨A, _, hA⟩ := hs
  have he : (u, e₀, ω) ∈ (Prod.map id Prod.snd) ⁻¹' A := by
    rw [hA]
    rfl
  have h : (u, e, ω) ∈ (Prod.map id Prod.snd) ⁻¹' A := he
  rw [hA] at h
  exact h

private theorem closed_stay (I : Set ℝ) (x : Plane) (ρ : ℝ) :
    IsClosed {X : Path | ∀ s ∈ I, X s ∈ Metric.closedBall x ρ} := by
  have he : {X : Path | ∀ s ∈ I, X s ∈ Metric.closedBall x ρ} =
      ⋂ s ∈ I, (fun X : Path => X s) ⁻¹' Metric.closedBall x ρ := by
    ext X
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact isClosed_biInter fun s _ => Metric.isClosed_closedBall.preimage (continuous_eval_const s)

private theorem full_mass_equation {η : Mollifier} {l : ℝ≥0∞} {d v t b : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ) (ht : 0 < t)
    (hb : 0 < b) (x : Plane) (ν : Kernel (Height × Ω) (Plane × Plane))
    (hν : ∀ᵐ q ∂(μ.prod P), ν q = (maximiser (t + b) q.1 x).prod (Measure.dirac x)) :
    let ζ (f : NoiseSpace l) (q : Height × Ω) := ξ f q.2
    ∀ᵐ q ∂(μ.prod P),
      mass η d v ζ (Icc 0 t) 0 (t + b) ν q =
        ENNReal.ofReal (Real.exp (smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x -
          smoothedHeight (t + b) q.1 x)) := by
  let : IsProbabilityMeasure μ := hμ.1
  dsimp only
  have hs := (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hμ.2.1
  have hf := (measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae
    (future_mass_eq_exp (η := η) hd hv hdl hlt hξ ht hb x)
  have he : Icc (0 : ℝ) t ∩ Icc 0 (t + b) = Icc 0 t :=
    inter_eq_left.mpr (Icc_subset_Icc_right (le_add_of_nonneg_right hb.le))
  filter_upwards [hν, hs, hf] with q hνq hsq hfq
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let : IsProbabilityMeasure (maximiser (t + b) q.1 x) :=
    (smoothedHeightCalculus q.1 ((heightBasics l hl hlt).2.2.2.2.1 _ hsq.1).1 _
      (add_pos ht hb)).1 x
  unfold mass
  rw [he, hνq, Measure.prod_dirac]
  exact ((MeasurableEmbedding.id.prodMk_right x).lintegral_map
    (fun p : Plane × Plane => ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc 0 t) X q.2)
      ∂bridge 0 (t + b) p.1 p.2)).trans (hfq q.1 hsq.1)

private theorem local_mass_version {η : Mollifier} {l : ℝ≥0∞} {d v t b : ℝ}
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ) (ht : 0 < t)
    (hb : 0 < b) (x : Plane) (ρ : ℝ) (ν : Kernel (Height × Ω) (Plane × Plane))
    [IsMarkovKernel ν]
    (hν : ∀ᵐ q ∂(μ.prod P), ν q = (maximiser (t + b) q.1 x).prod (Measure.dirac x)) :
    let S := {p : ℝ × Plane | p.1 ∈ Icc 0 t ∧ torusNorm l (p.2 - x) ≤ ρ + d / 8}
    let ζ (f : NoiseSpace l) (q : Height × Ω) := ξ f q.2
    ∃ F : Height × Ω → ℝ≥0∞, Measurable[(inferInstance : MeasurableSpace Height).prod
      (noiseSigma ξ S)] F ∧
      F =ᵐ[μ.prod P] restrictedMass η d v ζ (Icc 0 t) 0 (t + b) ν (Metric.closedBall x ρ) := by
  let : IsProbabilityMeasure μ := hμ.1
  let Q := μ.prod P
  let ζ (f : NoiseSpace l) (q : Height × Ω) := ξ f q.2
  let S := {p : ℝ × Plane | p.1 ∈ Icc 0 t ∧ torusNorm l (p.2 - x) ≤ ρ + d / 8}
  let R := {p : ℝ × Plane | p.1 ∈ Icc 0 t ∩ Icc 0 (t + b) ∧
    ∃ y ∈ Metric.closedBall x ρ, torusNorm l (p.2 - y) ≤ d / 8}
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hζ := StationaryProof.product_noise hξ μ
  have ht' : 0 < t + b := add_pos ht hb
  obtain ⟨g, hg, heg⟩ := locality η d v l hd hv hdl _ Q ζ hζ (Icc 0 t) measurableSet_Icc
    0 (t + b) ht' (fun _ => Metric.closedBall x ρ) (fun _ => Metric.isClosed_closedBall)
  have hRS : R ⊆ S := by
    rintro p ⟨hp, y, hy, hd'⟩
    refine ⟨hp.1, ?_⟩
    have hdist : dist (p.2 - x) (p.2 - y) = dist y x := by
      simp only [dist_eq_norm]
      congr 1
      abel
    exact (Metric.infDist_le_infDist_add_dist (s := lattice l) (x := p.2 - x) (y := p.2 - y)).trans
            (calc
        _ = torusNorm l (p.2 - y) + dist y x := by rw [hdist]; rfl
        _ ≤ _ := by linarith only [hd', Metric.mem_closedBall.mp hy])
  have hm : noiseSigma ζ R ≤ (noiseSigma ξ S).comap (Prod.snd : Height × Ω → Ω) :=
    (noiseSigma_pullback_le Prod.snd R).trans (MeasurableSpace.comap_mono
      (Regional.noiseSigma_mono hRS))
  have hg' := @discard_dummy_coordinate (Plane × Plane) Height Ω inferInstance (noiseSigma ξ S)
    (noiseSigma ζ R) hm g hg (0 : Height)
  obtain ⟨κ, hκ, hκeq⟩ := maximiserMeasurable.2.2.2 (t + b) ht' l hl hlt x
  let : IsMarkovKernel κ := hκ
  let K := κ.prod (Kernel.const Height (Measure.dirac x))
  let : IsMarkovKernel K := inferInstance
  let F (q : Height × Ω) := ∫⁻ z, g (z, 0, q.2) ∂K q.1
  refine ⟨F, ?_, ?_⟩
  · let : MeasurableSpace Ω := noiseSigma ξ S
    let K' : Kernel (Height × Ω) (Plane × Plane) := K.comap Prod.fst measurable_fst
    have hG : Measurable (fun p : (Height × Ω) × (Plane × Plane) =>
        g (p.2, 0, p.1.2)) := hg'.1.comp (measurable_snd.prodMk measurable_fst.snd)
    simpa only [F, K', Kernel.comap_apply] using hG.lintegral_kernel_prod_right' (κ := K')
  · have hs := (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hμ.2.1
    have H := heg ν inferInstance
    rw [tubeMass_const] at H
    filter_upwards [H, hν, hs] with q hq hνq hsq
    rw [hq]
    unfold F K
    rw [Kernel.prod_apply, Kernel.const_apply, hκeq _ hsq.1, ← hνq]
    apply lintegral_congr
    intro z
    exact (hg'.2 z q.1 q.2).symm

public theorem local_log_approximation {η : Mollifier} {l : ℝ≥0∞} {d v t b : ℝ}
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ) (ht : 0 < t)
    (hb : 0 < b) (x : Plane) {ρ L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (ν : Kernel (Height × Ω) (Plane × Plane)) [IsMarkovKernel ν]
    (hν : ∀ᵐ q ∂(μ.prod P), ν q = (maximiser (t + b) q.1 x).prod (Measure.dirac x))
    (m : ℝ)
    (hTail : sampledLaw η d v (μ.prod P) (fun f (q : Height × Ω) => ξ f q.2)
      (Icc 0 t) 0 (t + b) ν {q | ∃ s ∈ Icc 0 (t + b), ρ < ‖q.2 s - x‖} ≤ ENNReal.ofReal D)
    (hW : MemLp (fun q : Height × Ω =>
      smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x - smoothedHeight 1 q.1 x - m) 4 (μ.prod P)) :
    let S := {p : ℝ × Plane | p.1 ∈ Icc 0 t ∧ torusNorm l (p.2 - x) ≤ ρ + d / 8}
    let W (q : Height × Ω) :=
      smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x - smoothedHeight 1 q.1 x - m
    ∃ f : Height × Ω → ℝ, Measurable[(inferInstance : MeasurableSpace Height).prod
        (noiseSigma ξ S)] f ∧ MemLp f 2 (μ.prod P) ∧
      (∫ q, (W q - f q) ^ 2 ∂(μ.prod P)) ≤
        (2 / L ^ 2) * (∫ q, W q ^ 4 ∂(μ.prod P)) + (8 * (1 + L ^ 2)) * D := by
  let : IsProbabilityMeasure μ := hμ.1
  let Q := μ.prod P
  let ζ (f : NoiseSpace l) (q : Height × Ω) := ξ f q.2
  let S := {p : ℝ × Plane | p.1 ∈ Icc 0 t ∧ torusNorm l (p.2 - x) ≤ ρ + d / 8}
  let W (q : Height × Ω) :=
    smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x - smoothedHeight 1 q.1 x - m
  let B (h : Height) := smoothedHeight (t + b) h x - smoothedHeight 1 h x - m
  let I := Icc (0 : ℝ) t
  let M := mass η d v ζ I 0 (t + b) ν
  let A := {X : Path | ∀ s ∈ I, X s ∈ Metric.closedBall x ρ}
  have hA : MeasurableSet A := (closed_stay I x ρ).measurableSet
  have hζ := StationaryProof.product_noise hξ μ
  have ht' : 0 < t + b := add_pos ht hb
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have he : I ∩ Icc 0 (t + b) = I :=
    inter_eq_left.mpr (Icc_subset_Icc_right (le_add_of_nonneg_right hb.le))
  have hM := full_mass_equation hd hv hdl hlt hξ hμ ht hb x ν hν (η := η)
  have hM' : ∀ᵐ q ∂Q, M q ≠ 0 ∧ M q ≠ ⊤ := by
    filter_upwards [hM] with q hq
    change M q = _ at hq
    rw [hq]
    exact ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  have hMeas := pathMassMeasurability η d v l hd hv hdl _ Q ζ hζ 0 (t + b) ht'
    I measurableSet_Icc ν inferInstance 1 measurable_const
  rw [← mass_eq_pathMass] at hMeas
  obtain ⟨_, _, K, hK, hKe, hsample⟩ := hMeas.2 hM'
  rw [← sampledLaw_eq_pathSampledLaw] at hsample
  let : IsMarkovKernel K := hK
  let u (q : Height × Ω) := (K q Aᶜ).toReal
  have hu : Measurable u := ENNReal.measurable_toReal.comp (K.measurable_coe hA.compl)
  have hU (q : Height × Ω) : 0 ≤ u q ∧ u q ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa only [ENNReal.ofReal_one] using prob_le_one (μ := K q) (s := Aᶜ))⟩
  have hui : Integrable u Q := (memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ hU)
    hu.aestronglyMeasurable 1).integrable (by simp)
  have hul : (∫ q, u q ∂Q) ≤ D := by
    have hsub : (univ : Set (Height × Ω)) ×ˢ Aᶜ ⊆
        {q | ∃ s ∈ Icc 0 (t + b), ρ < ‖q.2 s - x‖} := by
      intro q hq
      have hh := hq.2
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, Metric.mem_closedBall,
        dist_eq_norm, not_le, exists_prop] at hh
      obtain ⟨s, hs, hbad⟩ := hh
      exact ⟨s, (Icc_subset_Icc_right (le_add_of_nonneg_right hb.le)) hs, hbad⟩
    have ht := (measure_mono hsub).trans hTail
    rw [hsample, Measure.compProd_apply_prod MeasurableSet.univ hA.compl, Measure.restrict_univ]
      at ht
    rw [show (∫ q, u q ∂Q) = (∫⁻ q, K q Aᶜ ∂Q).toReal from
      integral_toReal (K.measurable_coe hA.compl).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)]
    exact ENNReal.toReal_le_of_le_ofReal hD ht
  obtain ⟨R, hR, hRe⟩ := local_mass_version hd hv hdl hlt hξ hμ ht hb x ρ ν hν (η := η)
  let f (q : Height × Ω) := clippedLog L ((R q).toReal * Real.exp (B q.1))
  have hfm : Measurable[(inferInstance : MeasurableSpace Height).prod (noiseSigma ξ S)] f := by
    let : MeasurableSpace Ω := noiseSigma ξ S
    have hB : Measurable B := ((measurable_smooth_at (t + b) x).sub
      (measurable_smooth_at 1 x)).sub_const m
    exact measurable_clippedLog
      ((ENNReal.measurable_toReal.comp hR).mul (hB.comp measurable_fst).exp) L
  have hfm' : Measurable f :=
    hfm.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (Regional.noiseSigma_le hξ.toIsWhiteNoise))) le_rfl
  have hf : MemLp f 2 Q :=
    memLp_of_bounded (a := -L) (b := L)
      (ae_of_all _ fun q => abs_le.mp (norm_clippedLog_le hL.le _))
      hfm'.aestronglyMeasurable 2
  refine ⟨f, hfm, hf, ?_⟩
  have hfe : ∀ᵐ q ∂Q, 0 ≤ u q ∧ u q ≤ 1 ∧
      f q = clippedLog L (Real.exp (W q) * (1 - u q)) := by
    filter_upwards [hRe, hKe, hM, hM'] with q hRq hKq hMq hMp
    refine ⟨(hU q).1, (hU q).2, ?_⟩
    have hsum : K q A + K q Aᶜ = 1 := by rw [measure_add_measure_compl hA, measure_univ]
    have hratio : K q A = (M q)⁻¹ * R q := by
      rw [hKq, withDensity_apply _ hA]
      have hmw : Measurable (fun X => ENNReal.ofReal (weight η d v ζ I X q)) :=
        ENNReal.measurable_ofReal.comp (Measurability.measurable_weight_path η hd hv hl
          hζ.measurable_uncurry measurableSet_Icc (Metric.isBounded_Icc _ _) q)
      simp only [Pi.one_apply, one_mul, he]
      rw [lintegral_const_mul _ hmw, ← lintegral_indicator hA,
        Kernel.lintegral_comp _ _ _ (hmw.indicator hA), hRq]
      simp only [restrictedMass, Measurability.bridgeKernel_apply, A]
      rw [show Icc (0 : ℝ) t ∩ Icc 0 (t + b) = I from he]
    have hsum' := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one, hratio, ENNReal.toReal_mul, ENNReal.toReal_inv] at hsum'
    have hrel : (R q).toReal = (M q).toReal * (1 - u q) := by
      change ((M q).toReal)⁻¹ * (R q).toReal + u q = 1 at hsum'
      have hp := ENNReal.toReal_pos hMp.1 hMp.2
      have hh : (R q).toReal / (M q).toReal = 1 - u q :=
        (eq_sub_iff_add_eq).2 (by simpa only [div_eq_inv_mul] using hsum')
      exact ((div_eq_iff hp.ne').1 hh).trans (mul_comm _ _)
    unfold f
    rw [hrel]
    congr 1
    have hlog : (M q).toReal * Real.exp (B q.1) = Real.exp (W q) := by
      change M q = _ at hMq
      rw [hMq, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
      congr 1
      simp only [W, B]
      ring
    rw [mul_right_comm, hlog]
  exact (integral_sq_clippedLog_error hL hW hui hf hfe).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hul (by positivity)) _)

end KPZ
