module

public import KPZ.Proofs.Sec09b.Decorrelation.Shift
public import KPZ.Proofs.Foundations.Independence.Restrict
import KPZ.Proofs.Foundations.Independence.Isometry
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import KPZ.Proofs.Common.Independence

/-!
# Integration over the independent slab noise

Conditional expectation over the slab is integration over its marginal
configuration law at fixed exterior configuration. This realizes the
conditional expectation in the proof of Lemma 9.23 on arbitrary sample spaces.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.Decorrelation

open Foundations.NoiseGen

public noncomputable section

/-- The product measurable space of plane white noise evaluations. -/
abbrev Config := NoiseSpace ⊤ → ℝ

theorem measurable_timeSlab (a b : ℝ) : MeasurableSet (timeSlab a b) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem restrict_eq_self {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    {h : NoiseSpace ⊤} (hs : SupportedIn h S) : restrictNoise S hS h = h := by
  apply Lp.ext
  filter_upwards [restrictNoise_coeFn S hS h, hs] with p hp hz
  rw [hp]
  by_cases hm : p ∈ S
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm, hz hm]

theorem restrict_eq_zero {S R : Set (ℝ × Plane)} (hS : MeasurableSet S)
    {h : NoiseSpace ⊤} (hs : SupportedIn h R) (hd : Disjoint S R) :
    restrictNoise S hS h = 0 := by
  apply Lp.ext
  filter_upwards [restrictNoise_coeFn S hS h, hs, Lp.coeFn_zero ℝ 2 (spaceTimeMeasure ⊤)]
    with p hp hz h0
  rw [hp, h0, Pi.zero_apply]
  by_cases hm : p ∈ S
  · rw [indicator_of_mem hm, hz (disjoint_left.1 hd hm)]
  · exact indicator_of_notMem hm _

private theorem restrict_add_compl {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    (h : NoiseSpace ⊤) : restrictNoise S hS h + restrictNoise Sᶜ hS.compl h = h := by
  rw [← restrictNoise_union hS hS.compl disjoint_compl_right]
  exact restrict_eq_self _ (.of_forall fun p hp => by simp at hp)

theorem measurable_config {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) : Measurable (noiseConfig ξ) :=
  Measurable.of_eval (measurable_noise hξ)

private theorem noise_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) : ∀ᵐ ω ∂P, ξ 0 ω = 0 := by
  filter_upwards [noise_add_ae hξ 0 0] with ω hω
  simp only [zero_add] at hω
  linarith

private theorem ae_config_apply {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ι → ℝ} (h : ∀ i, ∀ᵐ ω ∂P, X ω i = Y ω i)
    {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    ∀ᵐ ω ∂P, g (X ω) = g (Y ω) := by
  let m : MeasurableSpace (ι → ℝ) :=
    { MeasurableSet' := fun s => ∀ᵐ ω ∂P, X ω ∈ s ↔ Y ω ∈ s
      measurableSet_empty := .of_forall fun _ => Iff.rfl
      measurableSet_compl := fun _ hS => hS.mono fun _ hw => not_congr hw
      measurableSet_iUnion := fun s hs =>
        (ae_all_iff.2 hs).mono fun _ hw => by simpa only [mem_iUnion] using exists_congr hw }
  have hm : (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) ≤ m := by
    unfold MeasurableSpace.pi
    refine iSup_le fun i S hS => ?_
    obtain ⟨B, _, rfl⟩ := hS
    exact (h i).mono fun _ hw => by simp only [mem_preimage, hw]
  have hq (q : ℚ) : ∀ᵐ ω ∂P, g (X ω) < q ↔ g (Y ω) < q :=
    hg.mono hm le_rfl (measurableSet_Iio (a := (q : ℝ)))
  filter_upwards [ae_all_iff.2 hq] with ω hw
  rcases lt_trichotomy (g (X ω)) (g (Y ω)) with hlt | heq | hgt
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    exact (not_lt_of_ge hq₂.le ((hw q).1 hq₁)).elim
  · exact heq
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hgt
    exact (not_lt_of_ge hq₂.le ((hw q).2 hq₁)).elim

/-- Evaluate the configuration on tests restricted to the given region. -/
@[expose] def clip {S : Set (ℝ × Plane)} (hS : MeasurableSet S) (z : Config) : Config :=
  fun h => z (restrictNoise S hS h)

private theorem measurable_clip {S : Set (ℝ × Plane)} (hS : MeasurableSet S) : Measurable (clip hS) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_clip_region {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    {S : Set (ℝ × Plane)} (hS : MeasurableSet S) :
    Measurable[noiseSigma ξ S] (clip hS ∘ noiseConfig ξ) := by
  let : MeasurableSpace Ω := noiseSigma ξ S
  refine measurable_pi_iff.2 fun h => measurable_iff_comap_le.2 ?_
  exact le_iSup₂ (f := fun h _ => MeasurableSpace.comap (ξ h) inferInstance)
    (restrictNoise S hS h) (restrictNoise_vanishes hS Subset.rfl h)

private theorem comap_clip {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    {S : Set (ℝ × Plane)} (hS : MeasurableSet S) :
    MeasurableSpace.comap (clip hS ∘ noiseConfig ξ) inferInstance = noiseSigma ξ S := by
  refine (measurable_clip_region hS).comap_le.antisymm ?_
  refine iSup₂_le fun h hh => ?_
  have hle := MeasurableSpace.comap_le_comap_pi
    (g := fun h ω => (clip hS (noiseConfig ξ ω)) h) h
  change MeasurableSpace.comap (fun ω => ξ (restrictNoise S hS h) ω) inferInstance ≤
    MeasurableSpace.comap (clip hS ∘ noiseConfig ξ) inferInstance at hle
  rwa [restrict_eq_self hS hh] at hle

/-- The exterior evaluations and the interior evaluations, with the latter
normalized to vanish at the zero test pointwise. -/
@[expose] def split (a b : ℝ) (z : Config) : Config × Config :=
  (clip (measurable_timeSlab a b).compl z,
    fun h => clip (measurable_timeSlab a b) z h - z 0)

theorem measurable_split (a b : ℝ) : Measurable (split a b) :=
  (measurable_clip _).prodMk (Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp (measurable_clip _)).sub (measurable_pi_apply 0))

/-- Add exterior and interior evaluations to assemble the noise configuration. -/
@[expose] def assemble (z : Config × Config) : Config := fun h => z.1 h + z.2 h

theorem measurable_assemble : Measurable assemble :=
  Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp measurable_fst).add
      ((measurable_pi_apply h).comp measurable_snd)

theorem ae_assemble_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ)
    {g : Config → ℝ} (hg : Measurable g) :
    ∀ᵐ ω ∂P, g (assemble (split a b (noiseConfig ξ ω))) = g (noiseConfig ξ ω) := by
  apply ae_config_apply _ hg
  intro h
  let hS := measurable_timeSlab a b
  have hadd := noise_add_ae hξ (restrictNoise _ hS h) (restrictNoise _ hS.compl h)
  rw [restrict_add_compl hS] at hadd
  filter_upwards [hadd, noise_zero hξ] with ω hw hz
  change ξ (restrictNoise _ hS.compl h) ω + (ξ (restrictNoise _ hS h) ω - ξ 0 ω) = ξ h ω
  rw [hw, hz, sub_zero, add_comm]

theorem split_map_eq_prod {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ) :
    let Z := split a b ∘ noiseConfig ξ
    P.map Z = (P.map (Prod.fst ∘ Z)).prod (P.map (Prod.snd ∘ Z)) := by
  dsimp only [Function.comp_def]
  let Z := split a b ∘ noiseConfig ξ
  have hm := (measurable_split a b).comp (measurable_config hξ)
  apply IndepFun.map_prod_eq_prod_map_map (hm.fst.aemeasurable) (hm.snd.aemeasurable)
  apply indep_of_indep_of_le (KPZ.indep_noiseSigma_of_disjoint hξ (S := (timeSlab a b)ᶜ)
    (T := timeSlab a b) disjoint_compl_left)
  · exact (measurable_clip_region (measurable_timeSlab a b).compl).comap_le
  · have hs : Measurable[noiseSigma ξ (timeSlab a b)] (Prod.snd ∘ Z) := by
      let : MeasurableSpace Ω := noiseSigma ξ (timeSlab a b)
      refine measurable_pi_iff.2 fun h => ?_
      have hc := (measurable_pi_apply h).comp
        (measurable_clip_region (ξ := ξ) (measurable_timeSlab a b))
      have hz : Measurable (ξ 0) := measurable_iff_comap_le.2 (le_iSup₂
        (f := fun h _ => MeasurableSpace.comap (ξ h) inferInstance) 0 (by
        filter_upwards [Lp.coeFn_zero ℝ 2 (spaceTimeMeasure ⊤)] with p hp _
        exact hp))
      exact hc.sub hz
    exact hs.comap_le

/-- Subtract the integral over the marginal law of the interior evaluations. -/
@[expose] def center (ν : Measure Config) (g : Config → ℝ) (z : Config × Config) : ℝ :=
  g (assemble z) - ∫ i, g (assemble (z.1, i)) ∂ν

theorem measurable_center {ν : Measure Config} [SFinite ν] {g : Config → ℝ}
    (hg : Measurable g) : Measurable (center ν g) :=
  (hg.comp measurable_assemble).sub
    ((hg.comp measurable_assemble).stronglyMeasurable.integral_prod_right'.measurable.comp
      measurable_fst)

theorem center_ae_slabEffect {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ)
    {g : Config → ℝ} (hg : Measurable g) (hi : Integrable (g ∘ noiseConfig ξ) P) :
    let Z := split a b ∘ noiseConfig ξ
    center (P.map (Prod.snd ∘ Z)) g ∘ Z =ᵐ[P]
      slabEffect P ξ a b (g ∘ noiseConfig ξ) := by
  intro Z
  let E := Prod.fst ∘ Z
  let μ := P.map E
  let ν := P.map (Prod.snd ∘ Z)
  let W := g ∘ assemble
  have hZ : Measurable Z := (measurable_split a b).comp (measurable_config hξ)
  have hE : Measurable E := hZ.fst
  have hEm : Measurable[offSlabSigma ξ a b] E := measurable_clip_region
    (measurable_timeSlab a b).compl
  have hW : Measurable W := hg.comp measurable_assemble
  have hmap : P.map Z = μ.prod ν := split_map_eq_prod hξ a b
  have hae : W ∘ Z =ᵐ[P] g ∘ noiseConfig ξ := ae_assemble_split hξ a b hg
  have hiW : Integrable W (μ.prod ν) := by
    rw [← hmap, integrable_map_measure hW.aestronglyMeasurable hZ.aemeasurable]
    exact hi.congr hae.symm
  let A (e : Config) := ∫ i, W (e, i) ∂ν
  have hA : Measurable A := hW.stronglyMeasurable.integral_prod_right'.measurable
  have hiA : Integrable A μ := hiW.integral_prod_left
  have hm : offSlabSigma ξ a b ≤ mΩ := Foundations.Regional.noiseSigma_le hξ
  have hmean : A ∘ E =ᵐ[P] P[g ∘ noiseConfig ξ | offSlabSigma ξ a b] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hi
      (fun s _ _ => (hiA.comp_measurable hE).integrableOn) ?_
      ((hA.comp hEm).aestronglyMeasurable)
    intro s hs _
    have hcomap : MeasurableSpace.comap E inferInstance = offSlabSigma ξ a b :=
      comap_clip (measurable_timeSlab a b).compl
    rw [← hcomap] at hs
    obtain ⟨B, hB, rfl⟩ := hs
    rw [← setIntegral_congr_ae (hE hB) (hae.mono fun _ hw _ => hw)]
    change (∫ ω in E ⁻¹' B, A (E ω) ∂P) = _
    rw [← setIntegral_map hB hA.aestronglyMeasurable hE.aemeasurable]
    have he : E ⁻¹' B = Z ⁻¹' (B ×ˢ univ) := by ext ω; simp [E]
    change _ = ∫ ω in E ⁻¹' B, W (Z ω) ∂P
    rw [he, ← setIntegral_map (hB.prod MeasurableSet.univ) hW.aestronglyMeasurable hZ.aemeasurable,
      hmap, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod W (hiW.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  filter_upwards [hae, hmean] with ω hw ha
  change W (Z ω) - A (E ω) = (g ∘ noiseConfig ξ) ω - (P[g ∘ noiseConfig ξ | offSlabSigma ξ a b]) ω
  exact congrArg₂ (· - ·) hw ha

end

end KPZ.Decorrelation
