module

public import KPZ.Proofs.Sec09b.Decorrelation.Split
import KPZ.Proofs.Foundations.Law.Mass
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Translating the centered noise observables

The shift preserves the configuration law and fixes exterior evaluations
(Section 9.4, the proof of Lemma 9.23). The fixed configuration representation of the
height allows the same conditional projection to be used at every shift.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Decorrelation

open Foundations.NoiseGen

public noncomputable section

/-- Translate a configuration by pulling back each evaluation test. -/
@[expose] def translate (a b : ℝ) (x : Plane) (z : Config) : Config :=
  fun h => z (shiftTest a b x h)

theorem measurable_translate (a b : ℝ) (x : Plane) : Measurable (translate a b x) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem translate_config {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (a b : ℝ) (x : Plane) :
    translate a b x ∘ noiseConfig ξ = noiseConfig (abruptShift ξ a b x) := rfl

theorem measurable_shifted_config {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ) :
    Measurable (fun p : Plane × Ω => translate a b p.1 (noiseConfig ξ p.2)) := by
  refine Measurable.of_eval fun h => ?_
  exact hξ.measurable_uncurry.comp (((measurable_shiftTest a b h).comp measurable_fst).prodMk
    measurable_snd)

theorem map_translate_config {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (a b : ℝ) (x : Plane) :
    P.map (translate a b x ∘ noiseConfig ξ) = P.map (noiseConfig ξ) := by
  rw [translate_config]
  exact Foundations.noiseLaw ⊤ Ω P _ (regular_abruptShift hξ a b x).toIsWhiteNoise
    Ω P ξ hξ.toIsWhiteNoise

private theorem offSlabSigma_translate {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (a b : ℝ) (x : Plane) : offSlabSigma (abruptShift ξ a b x) a b = offSlabSigma ξ a b := by
  unfold offSlabSigma noiseSigma
  refine iSup_congr fun h => iSup_congr fun hs => ?_
  change MeasurableSpace.comap (ξ (shiftTest a b x h)) inferInstance =
    MeasurableSpace.comap (ξ h) inferInstance
  rw [shiftTest_off x hs]

private theorem slabMap_mem_timeSlab (a b : ℝ) (x : Plane) (p : ℝ × Plane) :
    slabMap a b x p ∈ timeSlab a b ↔ p ∈ timeSlab a b := by
  rw [slabMap_apply]
  simp [timeSlab]

private theorem restrict_shiftTest {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    (a b : ℝ) (x : Plane) (h : NoiseSpace ⊤)
    (hmem : ∀ p, slabMap a b x p ∈ S ↔ p ∈ S) :
    restrictNoise S hS (shiftTest a b x h) = shiftTest a b x (restrictNoise S hS h) := by
  apply Lp.ext
  filter_upwards [restrictNoise_coeFn S hS (shiftTest a b x h), shiftTest_ae a b x h,
    shiftTest_ae a b x (restrictNoise S hS h),
    (slabMap_preserving a b x).quasiMeasurePreserving.ae (restrictNoise_coeFn S hS h)]
    with p hr ht ht' hr'
  rw [hr, ht', Function.comp_apply, hr']
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp, indicator_of_mem ((hmem p).2 hp), ht, Function.comp_apply]
  · rw [indicator_of_notMem hp, indicator_of_notMem (fun hh => hp ((hmem p).1 hh))]

private theorem shiftTest_zero (a b : ℝ) (x : Plane) : shiftTest a b x 0 = 0 := by
  apply Lp.ext
  filter_upwards [shiftTest_ae a b x 0, Lp.coeFn_zero ℝ 2 (spaceTimeMeasure ⊤),
    (slabMap_preserving a b x).quasiMeasurePreserving.ae
      (Lp.coeFn_zero ℝ 2 (spaceTimeMeasure ⊤))] with p ha hb hc
  rw [ha, Function.comp_apply, hc, hb]
  rfl

theorem translate_exterior (a b : ℝ) (x : Plane) (z : Config) :
    translate a b x (split a b z).1 = (split a b z).1 := by
  let hS := (measurable_timeSlab a b).compl
  ext h
  change z (restrictNoise _ hS (shiftTest a b x h)) = z (restrictNoise _ hS h)
  rw [restrict_shiftTest hS a b x h (fun p => not_congr (slabMap_mem_timeSlab a b x p))]
  rw [shiftTest_off x (restrictNoise_vanishes hS Subset.rfl h)]

theorem split_translate (a b : ℝ) (x : Plane) (z : Config) :
    split a b (translate a b x z) =
      ((split a b z).1, translate a b x (split a b z).2) := by
  apply Prod.ext
  · ext h
    change z (shiftTest a b x (restrictNoise _ (measurable_timeSlab a b).compl h)) =
      z (restrictNoise _ (measurable_timeSlab a b).compl h)
    rw [shiftTest_off x (restrictNoise_vanishes _ Subset.rfl h)]
  · ext h
    change z (shiftTest a b x (restrictNoise _ (measurable_timeSlab a b) h)) -
      z (shiftTest a b x 0) = z (restrictNoise _ (measurable_timeSlab a b)
        (shiftTest a b x h)) - z 0
    rw [shiftTest_zero, restrict_shiftTest _ a b x h (slabMap_mem_timeSlab a b x)]

/-- The probability law of the interior evaluations. -/
@[expose] def interiorLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) : Measure Config :=
  P.map (Prod.snd ∘ split a b ∘ noiseConfig ξ)

theorem interiorLaw_prob {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ) :
    IsProbabilityMeasure (interiorLaw P ξ a b) :=
  (Measure.isProbabilityMeasure_map_iff
    (((measurable_split a b).snd.comp (measurable_config hξ)).aemeasurable)).2 inferInstance

private theorem interiorLaw_abruptShift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (a b : ℝ) (x : Plane) :
    interiorLaw P (abruptShift ξ a b x) a b = interiorLaw P ξ a b := by
  change P.map ((fun z => (split a b z).2) ∘ noiseConfig (abruptShift ξ a b x)) =
    P.map ((fun z => (split a b z).2) ∘ noiseConfig ξ)
  rw [← Measure.map_map (measurable_split a b).snd
    (measurable_config (regular_abruptShift hξ a b x).toIsWhiteNoise),
    ← Measure.map_map (measurable_split a b).snd (measurable_config hξ.toIsWhiteNoise),
    ← translate_config, map_translate_config hξ]

theorem map_interiorLaw_translate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (a b : ℝ) (x : Plane) :
    (interiorLaw P ξ a b).map (translate a b x) = interiorLaw P ξ a b := by
  conv_rhs => rw [← interiorLaw_abruptShift hξ a b x]
  change (P.map ((fun z => (split a b z).2) ∘ noiseConfig ξ)).map (translate a b x) =
    P.map ((fun z => (split a b z).2) ∘ noiseConfig (abruptShift ξ a b x))
  rw [Measure.map_map (measurable_translate a b x)
    ((measurable_split a b).snd.comp (measurable_config hξ.toIsWhiteNoise))]
  congr 1
  funext ω
  exact (congrArg Prod.snd (split_translate a b x (noiseConfig ξ ω))).symm

/-- A common centered version on configuration space. -/
@[expose] def centered {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) (g : Config → ℝ) : Config → ℝ :=
  center (interiorLaw P ξ a b) g ∘ split a b

theorem measurable_centered {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (a b : ℝ) {g : Config → ℝ} (hg : Measurable g) :
    Measurable (centered P ξ a b g) := by
  let := interiorLaw_prob hξ a b
  exact (measurable_center hg).comp (measurable_split a b)

theorem slabEffect_congr_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) {f g : Ω → ℝ} (he : f =ᵐ[P] g) :
    slabEffect P ξ a b f =ᵐ[P] slabEffect P ξ a b g :=
  he.sub (condExp_congr_ae he)

theorem ae_centered_abruptShift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (a b : ℝ) (x : Plane) {g : Config → ℝ} (hg : Measurable g)
    (hi : Integrable (g ∘ noiseConfig (abruptShift ξ a b x)) P) :
    centered P ξ a b g ∘ noiseConfig (abruptShift ξ a b x) =ᵐ[P]
      slabEffect P ξ a b (g ∘ noiseConfig (abruptShift ξ a b x)) := by
  have he := center_ae_slabEffect (regular_abruptShift hξ a b x).toIsWhiteNoise a b hg hi
  change centered P (abruptShift ξ a b x) a b g ∘ noiseConfig (abruptShift ξ a b x) =ᵐ[P]
    slabEffect P (abruptShift ξ a b x) a b (g ∘ noiseConfig (abruptShift ξ a b x)) at he
  unfold centered at he ⊢
  rw [interiorLaw_abruptShift hξ a b x] at he
  simpa only [slabEffect, integrateSlab, offSlabSigma_translate] using he

theorem exists_heightConfig (η : Mollifier) {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ht : 2 ≤ t) :
    ∃ G : Config → ℝ, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsWhiteNoise ⊤ ξ P →
        twoEndedHeight η d v ξ 0 t 0 0 =ᵐ[P] G ∘ noiseConfig ξ := by
  let J := Icc (0 + 1) (t - 1) ∩ Icc 0 t
  let G (z : Config) := Real.log (Foundations.Law.massFun η d v ⊤ J 0 t 0 0
    (fun n => z (Foundations.Law.dense ⊤ n))).toReal
  have hJ : MeasurableSet J := measurableSet_Icc.inter measurableSet_Icc
  have hJf : volume J < ⊤ := (measure_mono inter_subset_left).trans_lt
    (Metric.isBounded_Icc _ _).measure_lt_top
  refine ⟨G, Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    ((Foundations.Law.measurable_massFun η hd hv ENNReal.zero_lt_top hJ hJf 0 t 0 0).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _))), ?_⟩
  intro Ω _ P _ ξ hξ
  have h₁ := Foundations.Law.ae_mass_eq_massFun η hd hv ENNReal.zero_lt_top hJ hJf 0 t 0 0 hξ
  have h₂ := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
    0 t (by simpa only [zero_add] using ht)).1
  filter_upwards [h₁, h₂] with ω hw hf
  have hm : twoEndedMass η d v ξ 0 t 0 0 ω =
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ J X ω) ∂bridge 0 t 0 0 := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
  change twoEndedHeight η d v ξ 0 t 0 0 ω = G (noiseConfig ξ ω)
  dsimp only [G, noiseConfig]
  rw [← hw, ← hm, hf 0 0, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

end

end KPZ.Decorrelation
