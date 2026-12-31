module

public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Probability.CondExpComap
import KPZ.Proofs.Foundations.Law.Mass
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.FactorsThrough
import KPZ.Proofs.Sec09b.Decorrelation.Split

/-!
# Translating the noise and conditioning on retained time intervals

The identity in Step 3 of the proof of Lemma 9.24 follows by pulling the conditional expectation
back from the common configuration law. Translations that agree on the retained times give the same
pullback.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Grouping

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

@[expose] public noncomputable def translate (g : ℝ → Plane) (ξ : NoiseSpace ⊤ → Ω → ℝ) :
    NoiseSpace ⊤ → Ω → ℝ :=
  mapNoise (l' := ⊤) (spaceTimeShift ⊤ 0 g) 1 ξ

private theorem shift_mp {g : ℝ → Plane} (hg : Measurable g) :
    MeasurePreserving (spaceTimeShift ⊤ 0 g) (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤) := by
  obtain ⟨hm, he⟩ := (spaceTimeMaps ⊤ (by simp)).1 0 g hg
  exact ⟨hm, he⟩

private theorem shift_apply (g : ℝ → Plane) (p : ℝ × Plane) :
    spaceTimeShift ⊤ 0 g p = (p.1, p.2 + g p.1) := by
  simp [spaceTimeShift, torusRep]

private noncomputable def pull (g : ℝ → Plane) (h : NoiseSpace ⊤) : NoiseSpace ⊤ :=
  noisePullback ⊤ ⊤ (spaceTimeShift ⊤ 0 g) 1 h

private theorem pull_ae {g : ℝ → Plane} (hg : Measurable g) (h : NoiseSpace ⊤) :
    (pull g h : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure ⊤] h ∘ spaceTimeShift ⊤ 0 g := by
  have hm := (Lp.memLp h).comp_measurePreserving (shift_mp hg)
  have hm' : MemLp (fun p => 1 * h (spaceTimeShift ⊤ 0 g p)) 2 (spaceTimeMeasure ⊤) := by
    simpa only [one_mul, Function.comp_def] using hm
  rw [pull, noisePullback, dite_eq_left hm']
  simpa only [one_mul, Function.comp_def] using hm'.coeFn_toLp

private theorem pull_neg {g : ℝ → Plane} (hg : Measurable g) (h : NoiseSpace ⊤) :
    pull g (pull (-g) h) = h := by
  apply Lp.ext
  filter_upwards [pull_ae hg (pull (-g) h),
    (shift_mp hg).quasiMeasurePreserving.ae (pull_ae hg.neg h)] with p hp hp'
  rw [hp]
  change pull (-g) h (spaceTimeShift ⊤ 0 g p) = _
  rw [hp']
  simp [shift_apply, Pi.neg_apply, add_assoc]

private theorem pull_supported {g : ℝ → Plane} (hg : Measurable g) {K : Set ℝ}
    {h : NoiseSpace ⊤} (hh : SupportedIn h (K ×ˢ Set.univ)) :
    SupportedIn (pull g h) (K ×ˢ Set.univ) := by
  filter_upwards [pull_ae hg h, (shift_mp hg).quasiMeasurePreserving.ae hh] with p hp hp' hK
  rw [hp]
  apply hp'
  simpa [shift_apply] using hK

public theorem translate_white {g : ℝ → Plane} (hg : Measurable g)
    (hξ : IsWhiteNoise ⊤ ξ P) : IsWhiteNoise ⊤ (translate g ξ) P :=
  (mapNoise_isWhiteNoise ⊤ ⊤ _ 1 (shift_mp hg).measurable (by norm_num)
    (by simpa using (shift_mp hg).map_eq) Ω P ξ hξ).1

omit mΩ in
private theorem sigma_translate {g : ℝ → Plane} (hg : Measurable g) (K : Set ℝ) :
    noiseSigma (translate g ξ) (K ×ˢ Set.univ) = noiseSigma ξ (K ×ˢ Set.univ) := by
  apply le_antisymm
  · exact iSup₂_le fun h hh => le_iSup₂_of_le (pull g h) (pull_supported hg hh) le_rfl
  · refine iSup₂_le fun h hh => le_iSup₂_of_le (pull (-g) h) (pull_supported hg.neg hh) ?_
    change MeasurableSpace.comap (ξ h) _ ≤
      MeasurableSpace.comap (ξ (pull g (pull (-g) h))) _
    rw [pull_neg hg]

private theorem pull_eq {g g' : ℝ → Plane} (hg : Measurable g) (hg' : Measurable g')
    {K : Set ℝ} (hgg' : Set.EqOn g g' K) {h : NoiseSpace ⊤}
    (hh : SupportedIn h (K ×ˢ Set.univ)) : pull g h = pull g' h := by
  apply Lp.ext
  filter_upwards [pull_ae hg h, pull_ae hg' h,
    (shift_mp hg).quasiMeasurePreserving.ae hh, (shift_mp hg').quasiMeasurePreserving.ae hh] with p hp hp' hz hz'
  rw [hp, hp']
  change h (spaceTimeShift ⊤ 0 g p) = h (spaceTimeShift ⊤ 0 g' p)
  by_cases hk : p.1 ∈ K
  · simp [shift_apply, hgg' hk]
  · have h1 := hz (by simpa [shift_apply] using hk)
    have h2 := hz' (by simpa [shift_apply] using hk)
    exact h1.trans h2.symm

private abbrev Config := NoiseSpace ⊤ → ℝ

private def coord : NoiseSpace ⊤ → Config → ℝ := fun h z => z h

omit mΩ in
private theorem sigma_comap (χ : NoiseSpace ⊤ → Ω → ℝ) (K : Set ℝ) :
    (noiseSigma coord (K ×ˢ Set.univ)).comap (noiseConfig χ) =
      noiseSigma χ (K ×ˢ Set.univ) := by
  simp only [noiseSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

private theorem config_condExp {ν : Measure Config} {χ : NoiseSpace ⊤ → Ω → ℝ}
    (hχ : IsWhiteNoise ⊤ χ P) (hν : ν = P.map (noiseConfig χ))
    {U : Config → ℝ} (hU : Integrable U ν) (K : Set ℝ) :
    P[U ∘ noiseConfig χ | noiseSigma χ (K ×ˢ Set.univ)] =ᵐ[P]
      (ν[U | noiseSigma coord (K ×ˢ Set.univ)]) ∘ noiseConfig χ := by
  rw [← sigma_comap]
  exact Foundations.condExpComap Ω Config P (noiseConfig χ) (KPZ.Decorrelation.measurable_config
    hχ) ν hν U hU _
    (iSup₂_le fun h _ => (measurable_pi_apply h).comap_le)

omit mΩ in
private theorem projected_agree {ν : Measure Config} {U : Config → ℝ} {K : Set ℝ}
    {g g' : ℝ → Plane} (hg : Measurable g) (hg' : Measurable g')
    (hgg' : Set.EqOn g g' K) (ω : Ω) :
    ν[U | noiseSigma coord (K ×ˢ Set.univ)] (noiseConfig (translate g ξ) ω) =
      ν[U | noiseSigma coord (K ×ˢ Set.univ)] (noiseConfig (translate g' ξ) ω) := by
  let R := {h : NoiseSpace ⊤ // SupportedIn h (K ×ˢ Set.univ)}
  let f : Config → R → ℝ := fun z h => z h
  have hm : noiseSigma coord (K ×ˢ Set.univ) = MeasurableSpace.comap f inferInstance := by
    unfold noiseSigma
    change (⨆ h, ⨆ _ : SupportedIn h (K ×ˢ Set.univ), MeasurableSpace.comap (coord h) _) = _
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup_subtype' (p := fun h => SupportedIn h (K ×ˢ Set.univ))
      (f := fun h _ => MeasurableSpace.comap (coord h) inferInstance)
  have hU := (stronglyMeasurable_condExp (μ := ν) (f := U)
    (m := noiseSigma coord (K ×ˢ Set.univ))).measurable
  have hU' : Measurable[MeasurableSpace.comap f inferInstance]
      (ν[U | noiseSigma coord (K ×ˢ Set.univ)]) := hm ▸ hU
  refine hU'.factorsThrough ?_
  funext h
  change ξ (pull g h) ω = ξ (pull g' h) ω
  rw [pull_eq hg hg' hgg' h.property]

private theorem height_config {η : Mollifier} {d v t : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (ht : 2 ≤ t) :
    ∃ U : Config → ℝ, Measurable U ∧
      ∀ {χ : NoiseSpace ⊤ → Ω → ℝ}, IsWhiteNoise ⊤ χ P →
      twoEndedHeight η d v χ 0 t 0 0 =ᵐ[P] U ∘ noiseConfig χ := by
  let I := Set.Icc (1 : ℝ) (t - 1) ∩ Set.Icc 0 t
  have hI : MeasurableSet I := measurableSet_Icc.inter measurableSet_Icc
  have hb : volume I < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  let U : Config → ℝ := fun z => Real.log (Foundations.Law.massFun η d v ⊤ I 0 t 0 0
    (fun n => z (Foundations.Law.dense ⊤ n))).toReal
  refine ⟨U, Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    ((Foundations.Law.measurable_massFun η hd hv (by simp) hI hb 0 t 0 0).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _))), ?_⟩
  intro χ hχ
  have hlog := Rough.height_ae_eq_log_mass (η := η) (s := 0) (t := t) hd hv le_top hχ
    (by simpa only [zero_add] using ht) (0 : Plane) (0 : Plane)
  have he := Foundations.Law.ae_mass_eq_massFun η hd hv (by simp) hI hb 0 t 0 0 hχ
  filter_upwards [hlog, he] with ω hω hω'
  rw [hω]
  unfold U Function.comp
  congr 2
  rw [mass, Kernel.const_apply, lintegral_dirac]
  simpa only [I, noiseConfig, zero_add] using hω'

public theorem effect_transport {η : Mollifier} {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ht : 2 ≤ t) (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ) :
    ∃ V : (NoiseSpace ⊤ → ℝ) → ℝ, Measurable V ∧ Integrable V (P.map (noiseConfig ξ)) ∧
      ∀ g : ℝ → Plane, Measurable g →
        slabEffect P (translate g ξ) a b (twoEndedHeight η d v (translate g ξ) 0 t 0 0) =ᵐ[P]
          V ∘ noiseConfig (translate g ξ) := by
  obtain ⟨U, hU, hUeq⟩ := height_config (P := P) (η := η) hd hv ht
  let ν := P.map (noiseConfig ξ)
  let K := (Set.Icc a b)ᶜ
  have he (χ : NoiseSpace ⊤ → Ω → ℝ) :
      offSlabSigma χ a b = noiseSigma χ (K ×ˢ Set.univ) := by
    have hset : (timeSlab a b)ᶜ = K ×ˢ (Set.univ : Set Plane) := by
      ext p
      simp [timeSlab, K]
    rw [offSlabSigma, hset]
  have hUint : Integrable U ν := by
    have hF := Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ 0 t
      (by simpa only [zero_add] using ht) 0 0 1 (by norm_num)
    exact (integrable_map_measure hU.aestronglyMeasurable (KPZ.Decorrelation.measurable_config
      hξ).aemeasurable).2
      ((hF.integrable le_rfl).congr (hUeq hξ))
  let V := U - ν[U | noiseSigma coord (K ×ˢ Set.univ)]
  have hM : noiseSigma coord (K ×ˢ Set.univ) ≤ (inferInstance : MeasurableSpace Config) :=
    iSup₂_le fun h _ => (measurable_pi_apply h).comap_le
  have hV : Measurable V := hU.sub (stronglyMeasurable_condExp.measurable.mono hM le_rfl)
  refine ⟨V, hV, hUint.sub integrable_condExp, ?_⟩
  intro g hg
  have hχ := translate_white hg hξ
  have hν : ν = P.map (noiseConfig (translate g ξ)) :=
    Foundations.noiseLaw ⊤ Ω P ξ hξ Ω P (translate g ξ) hχ
  have heq := hUeq hχ
  have hc := (condExp_congr_ae (m := noiseSigma (translate g ξ) (K ×ˢ Set.univ)) heq).trans
    (config_condExp hχ hν hUint K)
  rw [slabEffect, integrateSlab, he]
  filter_upwards [heq, hc] with ω hω hω'
  exact congrArg₂ (· - ·) hω hω'

omit mΩ in
private theorem translate_zero : translate (fun _ => 0) ξ = ξ := by
  have hm : Measurable (fun _ : ℝ => (0 : Plane)) := measurable_const
  have hp (h : NoiseSpace ⊤) : pull (fun _ => 0) h = h := by
    apply Lp.ext
    filter_upwards [pull_ae hm h] with p hp
    simpa [shift_apply, Function.comp_apply] using hp
  funext h ω
  change ξ (pull (fun _ => 0) h) ω = ξ h ω
  rw [hp]

omit mΩ in
public theorem translate_inverse {g : ℝ → Plane} (hg : Measurable g) :
    translate (-g) (translate g ξ) = ξ := by
  funext h ω
  change ξ (pull g (pull (-g) h)) ω = ξ h ω
  rw [pull_neg hg]

/-- Translated observables with a common configuration functional have equal conditional
expectations on the times where their translations coincide. -/
public theorem translate_condExp_agree (hξ : IsWhiteNoise ⊤ ξ P) (K : Set ℝ)
    {g g' : ℝ → Plane} (hg : Measurable g) (hg' : Measurable g')
    (hgg' : Set.EqOn g g' K)
    {V : (NoiseSpace ⊤ → ℝ) → ℝ} (hV : Integrable V (P.map (noiseConfig ξ)))
    {X X' : Ω → ℝ}
    (hX : X =ᵐ[P] V ∘ noiseConfig (translate g ξ))
    (hX' : X' =ᵐ[P] V ∘ noiseConfig (translate g' ξ)) :
    P[X | noiseSigma ξ (K ×ˢ Set.univ)] =ᵐ[P] P[X' | noiseSigma ξ (K ×ˢ Set.univ)] := by
  let ν := P.map (noiseConfig ξ)
  have key {k : ℝ → Plane} (hk : Measurable k) {Y : Ω → ℝ}
      (hY : Y =ᵐ[P] V ∘ noiseConfig (translate k ξ)) :
      P[Y | noiseSigma ξ (K ×ˢ Set.univ)] =ᵐ[P]
        ν[V | noiseSigma coord (K ×ˢ Set.univ)] ∘ noiseConfig (translate k ξ) := by
    have hχ := translate_white hk hξ
    have hν : ν = P.map (noiseConfig (translate k ξ)) :=
      Foundations.noiseLaw ⊤ Ω P ξ hξ Ω P (translate k ξ) hχ
    rw [← sigma_translate (ξ := ξ) hk K]
    exact (condExp_congr_ae hY).trans (config_condExp hχ hν hV K)
  have hmid : ν[V | noiseSigma coord (K ×ˢ Set.univ)] ∘ noiseConfig (translate g ξ) =ᵐ[P]
      ν[V | noiseSigma coord (K ×ˢ Set.univ)] ∘ noiseConfig (translate g' ξ) :=
    Eventually.of_forall (projected_agree hg hg' hgg')
  exact (key hg hX).trans (hmid.trans (key hg' hX').symm)

/-- Translations preserve the squared norm of an effect and of its residual after a
projection onto a set of retained time coordinates. -/
public theorem translate_effect_integrals {η : Mollifier} {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ht : 2 ≤ t) (hξ : IsWhiteNoise ⊤ ξ P) {g : ℝ → Plane} (hg : Measurable g)
    (a b : ℝ) (K : Set ℝ) :
    let D := fun χ => slabEffect P χ a b (twoEndedHeight η d v χ 0 t 0 0)
    (∫ ω, D (translate g ξ) ω ^ 2 ∂P) = (∫ ω, D ξ ω ^ 2 ∂P) ∧
    (∫ ω, (D (translate g ξ) ω - P[D (translate g ξ) | noiseSigma ξ (K ×ˢ Set.univ)] ω) ^ 2 ∂P) =
      (∫ ω, (D ξ ω - P[D ξ | noiseSigma ξ (K ×ˢ Set.univ)] ω) ^ 2 ∂P) := by
  intro D
  obtain ⟨V, hVm, hVi, hV⟩ := effect_transport (η := η) hd hv ht hξ a b
  let ν := P.map (noiseConfig ξ)
  let W := ν[V | noiseSigma coord (K ×ˢ Set.univ)]
  have hw : Measurable W :=
    stronglyMeasurable_condExp.measurable.mono
      (iSup₂_le fun h _ => (measurable_pi_apply h).comap_le) le_rfl
  have key (k : ℝ → Plane) (hk : Measurable k) :
      (∫ ω, D (translate k ξ) ω ^ 2 ∂P) = (∫ z, V z ^ 2 ∂ν) ∧
      (∫ ω, (D (translate k ξ) ω - P[D (translate k ξ) | noiseSigma ξ (K ×ˢ Set.univ)] ω) ^ 2 ∂P) =
        (∫ z, (V z - W z) ^ 2 ∂ν) := by
    have hχ := translate_white hk hξ
    have hν : ν = P.map (noiseConfig (translate k ξ)) :=
      Foundations.noiseLaw ⊤ Ω P ξ hξ Ω P (translate k ξ) hχ
    have hD : D (translate k ξ) =ᵐ[P] V ∘ noiseConfig (translate k ξ) := hV k hk
    have hC : P[D (translate k ξ) | noiseSigma ξ (K ×ˢ Set.univ)] =ᵐ[P] W ∘ noiseConfig (translate k ξ) := by
      rw [← sigma_translate (ξ := ξ) hk K]
      exact (condExp_congr_ae hD).trans (config_condExp hχ hν hVi K)
    have hMap {U : Config → ℝ} (hU : Measurable U) :
        (∫ ω, U (noiseConfig (translate k ξ) ω) ∂P) = ∫ z, U z ∂ν := by
      rw [hν, integral_map (KPZ.Decorrelation.measurable_config hχ).aemeasurable
        hU.aestronglyMeasurable]
    refine ⟨(integral_congr_ae (hD.fun_comp (· ^ 2))).trans (hMap (hVm.pow_const 2)), ?_⟩
    refine Eq.trans (integral_congr_ae ?_) (hMap ((hVm.sub hw).pow_const 2))
    filter_upwards [hD, hC] with ω hω hω'
    exact congrArg (· ^ 2) (congrArg₂ (· - ·) hω hω')
  have hz := key (fun _ => 0) measurable_const
  rw [translate_zero] at hz
  exact ⟨(key g hg).1.trans hz.1.symm, (key g hg).2.trans hz.2.symm⟩

end KPZ.Grouping
