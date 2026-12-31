module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
public import KPZ.Statements.PathMass
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Foundations.StartTransport
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Locality.Bridge

/-! Transport to the product experiment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof

open Foundations

/-- The annealed law of the height increment agrees with its law in the product experiment. -/
public theorem height_norm_product {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {μ : Measure Height} [IsProbabilityMeasure μ] {H : Ω → Height} (hH : Measurable H)
    (hmap : P.map H = μ) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    {t b : ℝ} (ht : 0 ≤ t) (y : Plane) (p : ℝ≥0∞) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    eLpNorm (fun ω => smoothedHeight b (flow η d v ξ 0 t (H ω) ω) y - smoothedHeight 1 (H ω) y) p P =
      eLpNorm (fun q : Height × Ω =>
        smoothedHeight b (flow η d v ζ 0 t q.1 q) y - smoothedHeight 1 q.1 y) p (μ.prod P) := by
  intro ζ
  let Q := μ.prod P
  have hζ := StationaryProof.product_noise hξ μ
  have hfmap : Q.map Prod.fst = μ := (measurePreserving_fst (μ := μ) (ν := P)).map_eq
  have hind' := StationaryProof.product_indep hξ μ (Ici 0 ×ˢ univ)
  have he := flowLaw η d v l hd hv hdl hlt Ω P ξ hξ _ Q ζ hζ 0 0 H Prod.fst hH measurable_fst
    (hmap.trans hfmap.symm) hper hind hind' 1 (fun _ => t) (fun _ => ht)
  simp only [zero_add] at he
  let f (z : Height × (Fin 1 → Height)) :=
    smoothedHeight b (z.2 0) y - smoothedHeight 1 z.1 y
  have hsmooth (s : ℝ) : Measurable (fun h : Height => smoothedHeight s h y) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hf : Measurable f := ((hsmooth b).comp ((measurable_pi_apply 0).comp measurable_snd)).sub
    ((hsmooth 1).comp measurable_fst)
  have hV := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ ht hH
  have hV' := StationaryProof.measurable_random_flow (η := η) hd hv hdl hζ ht measurable_fst
  have hL : Measurable (fun ω => (H ω, fun _ : Fin 1 => flow η d v ξ 0 t (H ω) ω)) :=
    hH.prodMk (Measurable.of_eval fun _ => hV)
  have hR : Measurable (fun q : Height × Ω => (q.1, fun _ : Fin 1 => flow η d v ζ 0 t q.1 q)) :=
    measurable_fst.prodMk (Measurable.of_eval fun _ => hV')
  have eL := eLpNorm_map_measure (μ := P) (p := p) hf.aestronglyMeasurable hL.aemeasurable
  have eR := eLpNorm_map_measure (μ := Q) (p := p) hf.aestronglyMeasurable hR.aemeasurable
  rw [he] at eL
  exact eL.symm.trans eR

/-- Transport the marginal of the sampled path, for the same endpoint kernel on height space. -/
public theorem sampled_path_product {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) [IsProbabilityMeasure μ]
    {H : Ω → Height} (hH : Measurable H) (hmap : P.map H = μ)
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    {t S : ℝ} (_ht : 0 ≤ t) (htS : t ≤ S) (hS : 0 < S) (y : Plane)
    (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ]
    (hκ : ∀ h : Height, IsPeriodic l h → κ h = (maximiser S h y).prod (Measure.dirac y)) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let ν := κ.comap H hH
    let ν' := κ.comap Prod.fst measurable_fst
    let L := sampledLaw η d v P ξ (Icc 0 t) 0 S ν
    let R := sampledLaw η d v (μ.prod P) ζ (Icc 0 t) 0 S ν'
    IsProbabilityMeasure L ∧ ∀ E : Set Path, MeasurableSet E → L (Prod.snd ⁻¹' E) = R (Prod.snd ⁻¹' E) := by
  intro ζ ν ν' L R
  let Q := μ.prod P
  let J := Icc (0 : ℝ) t
  let Sreg := J ×ˢ (univ : Set Plane)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hζ := StationaryProof.product_noise hξ μ
  have hmap' : Q.map (Prod.fst : Height × Ω → Height) = μ :=
    (measurePreserving_fst (μ := μ) (ν := P)).map_eq
  have hper := (StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  have hper' := (StationaryProof.start_support hl hlt hμ measurable_fst hmap').mono fun _ h => h.1
  have hν : ∀ᵐ ω ∂P, ν ω = (maximiser (S - 0) (H ω) y).prod (Measure.dirac y) :=
    hper.mono fun ω hω => by rw [sub_zero]; exact hκ _ hω
  have hν' : ∀ᵐ q ∂Q, ν' q = (maximiser (S - 0) q.1 y).prod (Measure.dirac y) :=
    hper'.mono fun q hq => by rw [sub_zero]; exact hκ _ hq
  have hindJ : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ Sreg) P :=
    indep_of_indep_of_le_right hind
    (Regional.noiseSigma_mono (ξ := ξ) (prod_mono Icc_subset_Ici_self (Subset.rfl : (univ : Set Plane) ⊆ univ)))
  have hindJ' := StationaryProof.product_indep hξ μ Sreg
  obtain ⟨hL, _, hlaw⟩ := sampledLawCongrStartLaw η l hlt Ω P ξ hξ _ Q ζ hζ d v hd hv hdl
    0 S hS J measurableSet_Icc (Icc_subset_Icc le_rfl htS) y H Prod.fst hH measurable_fst
    (hmap.trans hmap'.symm) hper hper' hindJ hindJ' ν ν' inferInstance inferInstance hν hν'
  refine ⟨hL, fun E hE => ?_⟩
  let f (p : Ω × Path) :=
    (H p.1, (fun g => ξ (restrictTest Sreg g) p.1), mass η d v ξ J 0 S ν p.1, p.2)
  let g (p : (Height × Ω) × Path) :=
    (p.1.1, (fun g => ζ (restrictTest Sreg g) p.1), mass η d v ζ J 0 S ν' p.1, p.2)
  change L.map f = R.map g at hlaw
  have hM : Measurable (mass η d v ξ J 0 S ν) := by
    rw [mass_eq_pathMass]
    exact Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry measurableSet_Icc 0 S ν measurable_const
  have hM' : Measurable (mass η d v ζ J 0 S ν') := by
    rw [mass_eq_pathMass]
    exact Measurability.measurable_pathMass η hd hv hl hζ.measurable_uncurry measurableSet_Icc 0 S ν' measurable_const
  have hf : Measurable f := (hH.comp measurable_fst).prodMk
    ((Measurable.of_eval fun a => (hξ.measurable_uncurry.of_uncurry_left (x := restrictTest Sreg a)).comp
      measurable_fst).prodMk ((hM.comp measurable_fst).prodMk measurable_snd))
  have hg : Measurable g := measurable_fst.fst.prodMk
    ((Measurable.of_eval fun a => (hζ.measurable_uncurry.of_uncurry_left (x := restrictTest Sreg a)).comp
      measurable_fst).prodMk ((hM'.comp measurable_fst).prodMk measurable_snd))
  let A : Set (Height × (NoiseSpace l → ℝ) × ℝ≥0∞ × Path) := (fun z => z.2.2.2) ⁻¹' E
  have hA : MeasurableSet A := measurable_snd.snd.snd hE
  have he := congrArg (fun Q => Q A) hlaw
  rw [Measure.map_apply hf hA, Measure.map_apply hg hA] at he
  exact he

end KPZ.BoundedInputProof
