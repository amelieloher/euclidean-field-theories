module

public import KPZ.Statements.Strong.Lemmas.Slopes
import KPZ.Proofs.Strong.Lemmas.SlopesRate
import KPZ.Proofs.Strong.TheoremC
import KPZ.Proofs.Closed.StrongLimitAttractsEverySlopeHolds
import KPZ.Proofs.Closed.StrongLimitHeightReconstructionHolds

/-! # Paper 2, Corollary 10.5 (every slope), with the probability bound

The conclusions of the original paper come from `strong_limit_attracts_every_slope_holds` (Corollary 11.17).
Its random height `hShear` is a.s. the reconstruction `F(𝓛^e)` of Lemma 11.16 (both are flat-start
limits of `𝓛^e`), so `(𝓛^e, hShear)` has the law of `(𝓛, h)` and is a strong limit; the rate then
comes from `slope_rate` (Lemma 10.3 of paper 2), and `Φ = slopeHeight e ∘ F ∘ shearLandscape e`.
The private lemmas `measurable_limitHeightSlice`, `measurable_kernelSlice`, `strongLimit_of_law`
are copied from `Proofs/Sec11/Slopes.lean`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Strong

private theorem measurable_limitHeightSlice (t : ℝ) :
    Measurable (fun h : LimitHeight => limitHeightSlice h t) :=
  ContinuousMap.measurable_iff_eval.2 fun x => ContinuousMap.measurable_eval (t, x)

private theorem measurable_kernelSlice (st : OrderedTimes) :
    Measurable (fun L : Landscape => kernelSlice L st) :=
  ContinuousMap.measurable_iff_eval.2 fun z => ContinuousMap.measurable_eval (st, z)


private theorem strongLimit_of_law {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z W : Ω → Landscape × LimitHeight} (hz : IsStrongLimit η Cw P Z)
    (hw : Measurable W) (hlaw : P.map W = P.map Z) : IsStrongLimit η Cw P W := by
  obtain ⟨S, hS, hm, hc⟩ := hz
  refine ⟨S, hS, hw, fun k m ts hs => ?_⟩
  let eval := fun z : Landscape × LimitHeight =>
    ((fun i => kernelSlice z.1 (ts i)), fun j => limitHeightSlice z.2 (hs j))
  have he : Measurable eval := (measurable_pi_iff.2 fun i =>
    (measurable_kernelSlice (ts i)).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun j => (measurable_limitHeightSlice (hs j)).comp measurable_snd)
  have heq : P.map (eval ∘ W) = P.map (eval ∘ Z) := by
    rw [← Measure.map_map he hw, hlaw, Measure.map_map he hm]
  let d := hc k m ts hs
  refine ⟨d.forall_aemeasurable, (he.comp hw).aemeasurable, ?_⟩
  have hprob : (⟨P.map (eval ∘ W), inferInstance⟩ :
      ProbabilityMeasure ((Fin k → KernelSlice) × (Fin m → Height))) =
      ⟨P.map (eval ∘ Z), inferInstance⟩ := Subtype.ext heq
  change Tendsto (β := ProbabilityMeasure ((Fin k → KernelSlice) × (Fin m → Height))) _ atTop (𝓝 (⟨P.map (eval ∘ W), inferInstance⟩ : ProbabilityMeasure ((Fin k → KernelSlice) × (Fin m → Height))))
  rw [hprob]
  exact d.tendsto

/-- **Corollary 10.5 of paper 2**, for strong limits in a window `𝔉_±(Cw)`. -/
public theorem everySlopeWindow : EverySlopeWindow.Stmt := by
  intro η Cw hCw e
  have hrate := fun (E : Set (ℝ × Plane)) (hE : IsCompact E) => slope_rate (η := η) hCw e hE
  choose! C c hC hc hR using hrate
  obtain ⟨F, hF, hrec⟩ := strong_limit_height_reconstruction_holds
  have hs : Measurable (shearLandscape e) := by unfold shearLandscape; fun_prop
  have hsl : Measurable (slopeHeight e) := by unfold slopeHeight; fun_prop
  refine ⟨C, c, fun L => slopeHeight e (F (shearLandscape e L)),
    fun E hE => ⟨hC E hE, hc E hE⟩, hsl.comp (hF.comp hs), ?_⟩
  intro Ω _ P _ Z hz
  obtain ⟨hlaw, hShear, hmS, hflat, hupat, hlast⟩ :=
    strong_limit_attracts_every_slope_holds η Cw hCw Ω P Z hz e
  have hmZ : Measurable Z := hz.choose_spec.2.1
  let L' := fun ω => shearLandscape e (Z ω).1
  let W := fun ω => (L' ω, F (L' ω))
  have hmL' : Measurable L' := hs.comp hmZ.fst
  have hmW : Measurable W := hmL'.prodMk (hF.comp hmL')
  have hlawW : P.map W = P.map Z := by
    let graph := fun l => (l, F l)
    have hgraph : Measurable graph := measurable_id.prodMk hF
    change P.map (graph ∘ L') = P.map Z
    rw [← Measure.map_map hgraph hmL', show P.map L' = P.map (fun ω => (Z ω).1) from hlaw,
      Measure.map_map hgraph hmZ.fst]
    exact Measure.map_congr ((hrec η Cw hCw Ω P Z hz).1.mono fun ω hw => Prod.ext rfl hw)
  have hw : IsStrongLimit η Cw P W := strongLimit_of_law hz hmW hlawW
  have heq : ∀ᵐ ω ∂P, hShear ω = F (L' ω) := by
    filter_upwards [hflat, (hrec η Cw hCw Ω P W hw).2] with ω h1 h2
    ext z
    exact tendsto_nhds_unique (h1 z.1 z.2).2 (h2 z.1 z.2).2
  have hV : IsStrongLimit η Cw P (fun ω => (shearLandscape e (Z ω).1, hShear ω)) := by
    refine strongLimit_of_law hz (hmL'.prodMk hmS) ?_
    rw [← hlawW]
    exact Measure.map_congr (heq.mono fun ω hω => Prod.ext rfl hω)
  refine ⟨hlaw, hShear, hmS, hflat, hupat, fun E hE S hS =>
    hR E hE Ω P (fun ω => (Z ω).1) hShear hV S hS, ?_, hlast⟩
  filter_upwards [heq] with ω hω
  rw [hω]

/-- **Corollary 10.5 of paper 2**, for the strong limits of paper 2 (units of `R_*`, `v ≤ V`). -/
public theorem everySlope : EverySlope.Stmt := by
  intro η V _ e
  obtain ⟨C, c, Φ, hpos, hΦ, h⟩ := everySlopeWindow η (max V 1) (le_max_right _ _) e
  exact ⟨C, c, Φ, hpos, hΦ, fun Ω _ P _ Z hz => h Ω P Z (isStrongLimit_of_star hz)⟩

end KPZ.Strong
