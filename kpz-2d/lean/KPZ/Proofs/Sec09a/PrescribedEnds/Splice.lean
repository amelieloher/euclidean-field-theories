module

public import KPZ.Proofs.Sec09a.PrescribedEnds.Observable
public import KPZ.Proofs.Sec09a.PrescribedEnds.Slab
public import KPZ.Proofs.Sec09a.PrescribedEnds.Shear
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Common.Noise

/-!
# Splicing the transformed slab with independent noise

For each fixed pair of square indices, the splice of the proof of Lemma 9.6 is
white under the independent product law. Its configuration is a measurable
function of the original crossing coordinates and the independent fresh
noise. Heights on a piece can use the noise assigned to that piece.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {l : ℝ≥0∞}
variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]

/-- Paste a transformed regional configuration into a fresh configuration. -/
@[expose] public noncomputable def blendNoise (S : ℝ × Plane → ℝ × Plane)
    (R : Set (ℝ × Plane)) (ξ' : NoiseSpace l → B → ℝ)
    (p : (NoiseSpace l → ℝ) × B) : NoiseSpace l → ℝ :=
  fun h => p.1 (noisePullback l l S 1 (restrictTest R h)) +
    ξ' (restrictTest Rᶜ h) p.2

public theorem measurable_blendNoise {ξ' : NoiseSpace l → B → ℝ}
    (hξ' : Measurable (Function.uncurry ξ')) (S : ℝ × Plane → ℝ × Plane)
    (R : Set (ℝ × Plane)) :
    Measurable (blendNoise S R ξ') := by
  apply Measurable.of_eval
  intro h
  exact ((measurable_pi_apply (noisePullback l l S 1 (restrictTest R h))).comp
    measurable_fst).add ((hξ'.of_uncurry_left (x := restrictTest Rᶜ h)).comp measurable_snd)

/-- The splice before taking its configuration. -/
@[expose] public noncomputable def splicedNoise (S : ℝ × Plane → ℝ × Plane)
    (R : Set (ℝ × Plane)) (ξ : NoiseSpace l → Ω → ℝ) (ξ' : NoiseSpace l → B → ℝ) :
    NoiseSpace l → (Ω × B) → ℝ :=
  resampleNoise (fun h p => mapNoise (l' := l) S 1 ξ h p.1) (fun h p => ξ' h p.2) R

private theorem paste_supported {S : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure l) (spaceTimeMeasure l))
    {R : Set (ℝ × Plane)} (hR : MeasurableSet R) (h : NoiseSpace l) :
    restrictTest (S ⁻¹' R) (noisePullback l l S 1 (restrictTest R h)) =
      noisePullback l l S 1 (restrictTest R h) := by
  apply KPZ.restrictTest_eq_of_supported (hS.measurable hR)
  apply pullback_supported hS
  filter_upwards [KPZ.restrictTest_ae hR h] with p hp hpR
  rw [hp, indicator_of_notMem hpR]

omit [MeasurableSpace Ω] [MeasurableSpace B] in
public theorem config_splicedNoise {S : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure l) (spaceTimeMeasure l))
    {R : Set (ℝ × Plane)} (hR : MeasurableSet R) (ξ : NoiseSpace l → Ω → ℝ)
    (ξ' : NoiseSpace l → B → ℝ) (p : Ω × B) :
    noiseConfig (splicedNoise S R ξ ξ') p =
      blendNoise S R ξ' (slabConfig ξ (S ⁻¹' R) p.1, p.2) := by
  funext h
  unfold noiseConfig splicedNoise blendNoise resampleNoise slabConfig mapNoise
  dsimp only
  rw [paste_supported hS hR h]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure B} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace l → B → ℝ}

public theorem white_shear {S : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure l) (spaceTimeMeasure l))
    (hξ : IsRegularWhiteNoise l ξ μ) :
    IsRegularWhiteNoise l (mapNoise (l' := l) S 1 ξ) μ := by
  have hm : (spaceTimeMeasure l).map S = ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure l := by
    simpa only [one_pow, inv_one, ENNReal.ofReal_one, one_smul] using hS.map_eq
  exact (mapNoise_isWhiteNoise l l S 1 hS.measurable one_ne_zero hm Ω μ ξ hξ.toIsWhiteNoise).2.1 hξ

/-- Both components of a deterministic splice on the product are independent regular noises. -/
public theorem regular_splicedNoise {S : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure l) (spaceTimeMeasure l))
    {R : Set (ℝ × Plane)} (hR : MeasurableSet R)
    (hξ : IsRegularWhiteNoise l ξ μ) (hξ' : IsRegularWhiteNoise l ξ' P) :
    IsRegularWhiteNoise l (splicedNoise S R ξ ξ') (μ.prod P) := by
  let χ := mapNoise (l' := l) S 1 ξ
  have hχ : IsRegularWhiteNoise l χ μ := white_shear hS hξ
  obtain ⟨h₁, h₂, hind⟩ := Foundations.noiseProduct l Ω μ χ hχ B P ξ' hξ'
  have hle : noiseSigma (fun h (p : Ω × B) => χ h p.1) univ ≤
      MeasurableSpace.comap Prod.fst inferInstance := by
    unfold noiseSigma
    refine iSup₂_le fun h _ => ?_
    change MeasurableSpace.comap (χ h ∘ (Prod.fst : Ω × B → Ω)) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hχ.measurable_uncurry.of_uncurry_left (x := h)).comap_le
  exact (Foundations.regularStability l (Ω × B) (μ.prod P) _ h₁).2.2 _ h₂
    (indep_of_indep_of_le_left hind hle) R hR

public theorem law_blendNoise {S : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure l) (spaceTimeMeasure l))
    {R : Set (ℝ × Plane)} (hR : MeasurableSet R)
    (hξ : IsRegularWhiteNoise l ξ μ) (hξ' : IsRegularWhiteNoise l ξ' P) :
    ((μ.map (slabConfig ξ (S ⁻¹' R))).prod P).map (blendNoise S R ξ') =
      P.map (noiseConfig ξ') := by
  have h1 := measurable_slabConfig hξ.measurable_uncurry (S ⁻¹' R)
  have h2 := measurable_blendNoise hξ'.measurable_uncurry S R
  have hwhite := (regular_splicedNoise hS hR hξ hξ').toIsWhiteNoise
  calc
    _ = ((μ.map (slabConfig ξ (S ⁻¹' R))).prod (P.map id)).map (blendNoise S R ξ') := by
      rw [Measure.map_id]
    _ = (μ.prod P).map (noiseConfig (splicedNoise S R ξ ξ')) := by
      rw [Measure.map_prod_map μ P h1 measurable_id, Measure.map_map h2 (h1.prodMap measurable_id)]
      congr
      funext p
      exact (config_splicedNoise hS hR ξ ξ' p).symm
    _ = _ := Foundations.noiseLaw l (Ω × B) (μ.prod P) _ hwhite B P ξ' hξ'.toIsWhiteNoise

private theorem white_zero {W : Type} [MeasurableSpace W] {M : Measure W}
    [IsProbabilityMeasure M] {χ : NoiseSpace l → W → ℝ} (hχ : IsWhiteNoise l χ M) :
    χ 0 =ᵐ[M] (0 : W → ℝ) := by
  have h0 := Foundations.Noise.whiteNoiseToL2_ae_eval hχ 0
  rw [map_zero] at h0
  exact h0.symm.trans (Lp.coeFn_zero ℝ 2 M)

/-- In a chosen region, the splice uses the corresponding input on each supported test. -/
public theorem ae_resample_eq_left {W : Type} [MeasurableSpace W] {M : Measure W}
    [IsProbabilityMeasure M] {χ χ' : NoiseSpace l → W → ℝ} (hχ' : IsWhiteNoise l χ' M)
    {R : Set (ℝ × Plane)} (hR : MeasurableSet R) {h : NoiseSpace l}
    (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → h p = 0) :
    resampleNoise χ χ' R h =ᵐ[M] χ h := by
  have hzero := KPZ.restrictTest_eq_zero hR.compl (by simpa only [compl_compl] using hh)
  filter_upwards [white_zero hχ'] with w hw
  change χ (restrictTest R h) w + χ' (restrictTest Rᶜ h) w = _
  rw [KPZ.restrictTest_eq_of_supported hR hh, hzero, hw, Pi.zero_apply, add_zero]

public theorem ae_resample_eq_right {W : Type} [MeasurableSpace W] {M : Measure W}
    [IsProbabilityMeasure M] {χ χ' : NoiseSpace l → W → ℝ} (hχ : IsWhiteNoise l χ M)
    {R : Set (ℝ × Plane)} (hR : MeasurableSet R) {h : NoiseSpace l}
    (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Rᶜ → h p = 0) :
    resampleNoise χ χ' R h =ᵐ[M] χ' h := by
  filter_upwards [ae_resample_eq_left (χ := χ') hχ hR.compl hh] with w hw
  simpa only [resampleNoise, compl_compl, add_comm] using hw

end KPZ.PrescribedEnds
