module

public import KPZ.Proofs.Sec09a.LocalTest.TubeWeights
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Measurability.Weight

/-!
# Bounded test versions and the tube approximation

The full test is measurable for noise in the central quarter. Its tube approximation
is measurable in the enlarged moving tube. The (L¹) difference is controlled by
the free probability of the discarded paths, as in Step 4 of the proof of Lemma 9.10.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- Truncating in the extended nonnegative reals before conversion also gives a bounded
measurable version at sample points where a mass is infinite. -/
@[expose] public noncomputable def clipMass (B : ℝ) (M : ℝ≥0∞) : ℝ :=
  (min M (ENNReal.ofReal B)).toReal

public theorem measurable_clipMass (B : ℝ) : Measurable (clipMass B) :=
  ENNReal.measurable_toReal.comp (measurable_id.min measurable_const)

public theorem clipMass_mem {B : ℝ} (hB : 0 ≤ B) (M : ℝ≥0∞) : 0 ≤ clipMass B M ∧ clipMass B M ≤ B := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right M (ENNReal.ofReal B))).trans_eq
    (ENNReal.toReal_ofReal hB)

public theorem clipMass_eq_min {B : ℝ} (hB : 0 ≤ B) {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    clipMass B M = min M.toReal B := by
  unfold clipMass
  rcases le_total M (ENNReal.ofReal B) with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.toReal_ofReal hB ▸ ENNReal.toReal_mono ENNReal.ofReal_ne_top h)]
  · rw [min_eq_right h, ENNReal.toReal_ofReal hB, min_eq_right
      (ENNReal.toReal_ofReal hB ▸ ENNReal.toReal_mono hM h)]

/-- The deterministic bridge-mixture law gives the same test mass. -/
public theorem testMass_eq_lawMass {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ) (x u : Plane) :
    testMass η d v ξ t x u =
      lawMass η d v ξ (Icc (t + 3 / 8) (t + 5 / 8)) (t + 3 / 8) (t + 5 / 8)
        (bridgeMixture (t + 3 / 8) (t + 5 / 8) (testEnds x u)) := by
  funext ω
  let a := t + 3 / 8
  let b := t + 5 / 8
  have hw : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (Icc a b) X ω)) :=
    ENNReal.measurable_ofReal.comp
      (Foundations.Measurability.measurable_weight_path η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
        hξ.measurable_uncurry measurableSet_Icc (Metric.isBounded_Icc a b) ω)
  simp only [lawMass, inter_self, testMass, mass, Kernel.const_apply]
  exact (lintegral_bridgeMixture a b _ hw).symm

/-- The bounded full test can be chosen measurable for the noise in the middle half. -/
public theorem exists_clippedTest {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ) (x u : Plane) {B : ℝ} (hB : 0 ≤ B) :
    ∃ F : Ω → ℝ, Measurable[noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))] F ∧
      (∀ ω, 0 ≤ F ω ∧ F ω ≤ B) ∧ F =ᵐ[P] fun ω => clipMass B (testMass η d v ξ t x u ω) := by
  let a := t + 3 / 8
  let b := t + 5 / 8
  let μ := bridgeMixture a b (testEnds x u)
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨M, hM, hMae⟩ := confinedLawMass_version hξ η hd hv hdl hab (fun _ => univ)
    (fun _ => isClosed_univ) μ (S := timeSlab (t + 1 / 4) (t + 3 / 4))
    (fun p hp => by
      have hpa : t + 3 / 8 ≤ p.1 := hp.1.1
      have hpb : p.1 ≤ t + 5 / 8 := hp.1.2
      exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)
  have he : {X : Path | ∀ q ∈ Icc a b, X q ∈ (univ : Set Plane)} = univ := by
    ext X
    simp only [mem_ofPred_eq, mem_univ, implies_true]
  rw [he, Measure.restrict_univ, ← testMass_eq_lawMass hξ η hd hv hdl t x u] at hMae
  exact ⟨fun ω => clipMass B (M ω), (measurable_clipMass B).comp hM,
    fun _ => clipMass_mem hB _, hMae.fun_comp (clipMass B)⟩

/-- The bounded version of the confined test uses its own enlarged moving tube. -/
public theorem exists_clippedTubeTest {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (t : ℝ) (x u : Plane) (R : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    let a := t + 3 / 8
    let b := t + 5 / 8
    let μ := (bridgeMixture a b (testEnds x u)).restrict (testTube t x u R)
    ∃ F : Ω → ℝ, Measurable[noiseSigma ξ (tubeRegion l d t x u R)] F ∧
      (∀ ω, 0 ≤ F ω ∧ F ω ≤ B) ∧
      F =ᵐ[P] fun ω => clipMass B (lawMass η d v ξ (Icc a b) a b μ ω) := by
  let a := t + 3 / 8
  let b := t + 5 / 8
  let μ := bridgeMixture a b (testEnds x u)
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨M, hM, hMae⟩ := confinedLawMass_version hξ η hd hv hdl hab
    (fun q => Metric.closedBall (x + (q - a) • u) (R / 4)) (fun _ => Metric.isClosed_closedBall)
    μ (tube_locality_subset l d t x u R)
  exact ⟨fun ω => clipMass B (M ω), (measurable_clipMass B).comp hM,
    fun _ => clipMass_mem hB _, hMae.fun_comp (clipMass B)⟩

private theorem abs_min_sub_min_le {a b d : ℝ} (ha : a ≤ b) :
    |min b d - min a d| ≤ b - a := by
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right _ ha))]
  by_cases hb : b ≤ d
  · rw [min_eq_left hb, min_eq_left (ha.trans hb)]
  · rw [min_eq_right (le_of_not_ge hb)]
    by_cases h : a ≤ d
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right (le_of_not_ge h)]
      linarith

private theorem clippedL1_of_add {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M Mr Md : Ω → ℝ≥0∞} (hMeas : Measurable M) (hMr : Measurable Mr) (hMd : Measurable Md)
    (hM : (∫⁻ ω, M ω ∂P) ≠ ⊤) (hMdFin : (∫⁻ ω, Md ω ∂P) ≠ ⊤)
    (hpart : ∀ ω, M ω = Mr ω + Md ω) {B : ℝ} (hB : 0 ≤ B) {F G : Ω → ℝ}
    (hF : F =ᵐ[P] fun ω => clipMass B (M ω))
    (hG : G =ᵐ[P] fun ω => clipMass B (Mr ω)) :
    (∫ ω, |F ω - G ω| ∂P) ≤ (∫⁻ ω, Md ω ∂P).toReal := by
  have hae : ∀ᵐ ω ∂P, |F ω - G ω| ≤ (Md ω).toReal := by
    filter_upwards [hF, hG, ae_lt_top hMeas hM] with ω hFω hGω hω
    have hr : Mr ω ≤ M ω := hpart ω ▸ le_self_add
    have hrd : Md ω ≤ M ω := hpart ω ▸ le_add_self
    have hf := (hr.trans_lt hω).ne
    have hd' := (hrd.trans_lt hω).ne
    rw [hFω, hGω, clipMass_eq_min hB hω.ne, clipMass_eq_min hB hf, hpart ω, ENNReal.toReal_add hf hd']
    exact (abs_min_sub_min_le (le_add_of_nonneg_right ENNReal.toReal_nonneg : (Mr ω).toReal ≤ _)).trans_eq (add_sub_cancel_left _ _)
  have hMdInt : Integrable (fun ω => (Md ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hMd.aemeasurable hMdFin
  have hFmeas : AEStronglyMeasurable F P := ((measurable_clipMass B).comp hMeas).aestronglyMeasurable.congr hF.symm
  have hGmeas : AEStronglyMeasurable G P := ((measurable_clipMass B).comp hMr).aestronglyMeasurable.congr hG.symm
  have hint : Integrable (fun ω => |F ω - G ω|) P :=
    hMdInt.mono' (continuous_abs.comp_aestronglyMeasurable (hFmeas.sub hGmeas)) (hae.mono fun ω hω => by simpa only [Real.norm_eq_abs, abs_abs] using hω)
  exact (integral_mono_ae hint hMdInt hae).trans_eq
    (integral_toReal hMd.aemeasurable (ae_lt_top hMd hMdFin))

private theorem lawMass_split {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) (d v : ℝ) (I : Set ℝ)
    (a b : ℝ) (μ : Measure Path) {T : Set Path} (hT : MeasurableSet T) (ω : Ω) :
    lawMass η d v ξ I a b μ ω =
      lawMass η d v ξ I a b (μ.restrict T) ω + lawMass η d v ξ I a b (μ.restrict Tᶜ) ω := by
  unfold lawMass
  rw [← lintegral_add_measure, Measure.restrict_add_restrict_compl hT]

/-- Truncation does not amplify the discarded mass. -/
public theorem clippedLawMass_L1 {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {I : Set ℝ} (hI : MeasurableSet I)
    (a b : ℝ) (μ : Measure Path) [IsFiniteMeasure μ] {T : Set Path} (hT : MeasurableSet T)
    {B : ℝ} (hB : 0 ≤ B) {F G : Ω → ℝ}
    (hF : F =ᵐ[P] fun ω => clipMass B (lawMass η d v ξ I a b μ ω))
    (hG : G =ᵐ[P] fun ω => clipMass B (lawMass η d v ξ I a b (μ.restrict T) ω)) :
    (∫ ω, |F ω - G ω| ∂P) ≤ (μ Tᶜ).toReal := by
  let M := lawMass η d v ξ I a b μ
  let Md := lawMass η d v ξ I a b (μ.restrict Tᶜ)
  let J := I ∩ Icc a b
  have hj : Bornology.IsBounded J := (Metric.isBounded_Icc a b).subset inter_subset_right
  have hJ : MeasurableSet J := hI.inter measurableSet_Icc
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let W := fun (p : Path × Ω) => ENNReal.ofReal (weight η d v ξ J p.1 p.2)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry hJ hj)
  have hm (ν : Measure Path) [IsFiniteMeasure ν] : Measurable (lawMass η d v ξ I a b ν) :=
    @Measurable.lintegral_prod_left' Path Ω _ _ ν _ W hW
  have hM : (∫⁻ ω, M ω ∂P) < ⊤ := by
    rw [lintegral_lawMass_finite hξ η hd hv hdl hI a b μ]
    exact measure_lt_top _ _
  have hmean : (∫⁻ ω, Md ω ∂P) = μ Tᶜ := by
    rw [lintegral_lawMass_finite hξ η hd hv hdl hI a b (μ.restrict Tᶜ), Measure.restrict_apply_univ]
  have hMdFin : (∫⁻ ω, Md ω ∂P) ≠ ⊤ := by
    rw [hmean]
    exact (measure_lt_top _ _).ne
  exact (clippedL1_of_add (hm μ) (hm (μ.restrict T)) (hm (μ.restrict Tᶜ)) hM.ne hMdFin (lawMass_split η d v I a b μ hT) hB hF hG).trans_eq
    (congrArg ENNReal.toReal hmean)

end KPZ.LocalTest
