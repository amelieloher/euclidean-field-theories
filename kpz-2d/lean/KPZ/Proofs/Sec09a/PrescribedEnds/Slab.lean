module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Independence.Restrict
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.Common.Independence

/-!
# Configuration on a slab and shear of the crossing noise

The configuration of the restricted tests generates the regional sigma
algebra. Pulling back a restricted test by the affine shear in
the proof of Lemma 9.6 gives a test supported in the original crossing slab.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω]

/-- The configuration of the restriction of the noise to a region. -/
@[expose] public noncomputable def slabConfig (ξ : NoiseSpace l → Ω → ℝ)
    (S : Set (ℝ × Plane)) (ω : Ω) : NoiseSpace l → ℝ :=
  fun h => ξ (restrictTest S h) ω

public theorem measurable_slabConfig {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : Measurable (Function.uncurry ξ)) (S : Set (ℝ × Plane)) :
    Measurable (slabConfig ξ S) :=
  Measurable.of_eval fun _ => hξ.of_uncurry_left

private theorem coordinate_supported {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    (h : NoiseSpace l) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → restrictTest S h p = 0 := by
  filter_upwards [KPZ.restrictTest_ae hS h] with p hp hnot
  rw [hp, indicator_of_notMem hnot]

omit [MeasurableSpace Ω] in
public theorem comap_slabConfig {ξ : NoiseSpace l → Ω → ℝ}
    {S : Set (ℝ × Plane)} (hS : MeasurableSet S) :
    MeasurableSpace.comap (slabConfig ξ S) inferInstance = noiseSigma ξ S := by
  change MeasurableSpace.comap (slabConfig ξ S) MeasurableSpace.pi = noiseSigma ξ S
  unfold MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def, slabConfig]
  refine le_antisymm (iSup_le fun h => ?_) (iSup₂_le fun h hh => ?_)
  · exact le_iSup₂_of_le (restrictTest S h) (coordinate_supported hS h) le_rfl
  · exact le_iSup_of_le (restrictTest S h)
      (by simpa only [KPZ.restrictTest_eq_of_supported hS hh] using le_rfl)

public theorem measurable_timeSlab (a b : ℝ) : MeasurableSet (timeSlab a b) :=
  measurableSet_Icc.prod MeasurableSet.univ

private theorem past_crossing_null (a b : ℝ) :
    spaceTimeMeasure l (timeSlab 0 a ∩ timeSlab a b) = 0 := by
  have hsub : timeSlab 0 a ∩ timeSlab a b ⊆ ({a} : Set ℝ) ×ˢ (univ : Set Plane) :=
    fun z hz => ⟨le_antisymm hz.1.1.2 hz.2.1.1, mem_univ _⟩
  apply measure_mono_null hsub
  have hz : (volume : Measure (ℝ × Plane)) (({a} : Set ℝ) ×ˢ (univ : Set Plane)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  exact le_antisymm ((Measure.restrict_le_self (μ := (volume : Measure (ℝ × Plane)))) _ |>.trans_eq hz)
    zero_le

public theorem indep_past_crossing {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (a b : ℝ) :
    IndepFun (slabConfig ξ (timeSlab 0 a)) (slabConfig ξ (timeSlab a b)) P := by
  change Indep (MeasurableSpace.comap (slabConfig ξ (timeSlab 0 a)) inferInstance)
    (MeasurableSpace.comap (slabConfig ξ (timeSlab a b)) inferInstance) P
  rw [comap_slabConfig (measurable_timeSlab 0 a), comap_slabConfig (measurable_timeSlab a b)]
  exact KPZ.indep_noiseSigma hξ (past_crossing_null a b)

end KPZ.PrescribedEnds
