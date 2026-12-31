module

public import SigmaModel.Defs.Point.Range
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Bounded projections on site labels for RangeWaveLayer and RangeWave, L7407–L7427. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.WaveLayer

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {n : ℕ} {ν : Measure (Config ι n)}

open Classical in
/-- Keep the labels in a set, as a contraction on the counting-measure form space. -/
noncomputable def siteMask (S : Set ι) : FormL2 ν →L[ℂ] FormL2 ν :=
  let A : Set (Config ι n × ι) := Prod.snd ⁻¹' S
  let mS : MeasurableSet A := measurable_snd (Set.to_countable S).measurableSet
  let hmem (d : FormL2 ν) := (Lp.memLp d).indicator mS
  LinearMap.mkContinuous
    { toFun := fun d => (hmem d).toLp _
      map_add' := fun d e => by
        apply Lp.ext
        filter_upwards [(hmem (d+e)).coeFn_toLp, (hmem d).coeFn_toLp,
          (hmem e).coeFn_toLp, Lp.coeFn_add d e,
          Lp.coeFn_add ((hmem d).toLp _) ((hmem e).toLp _)] with z hz hd he hde hsum
        rw [hz, hsum, Pi.add_apply, hd, he]
        by_cases h : z ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]
          exact hde
        · simp [Set.indicator, h]
      map_smul' := fun a d => by
        apply Lp.ext
        filter_upwards [(hmem (a • d)).coeFn_toLp, (hmem d).coeFn_toLp,
          Lp.coeFn_smul a d, Lp.coeFn_smul a ((hmem d).toLp _)] with z hz hd hsm hsum
        simp only [RingHom.id_apply]
        rw [hz, hsum, Pi.smul_apply, hd]
        by_cases h : z ∈ A <;> simp [Set.indicator, h, hsm] } 1
    (fun d => by
      change ‖(hmem d).toLp _‖ ≤ 1 * ‖d‖
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hmem d).coeFn_toLp]
      exact ENNReal.toReal_mono (ne_of_lt (Lp.memLp d).eLpNorm_lt_top)
        (eLpNorm_indicator_le _ mS))

open Classical in
/-- Pointwise representative of the label projection. -/
theorem siteMask_ae (S : Set ι) (d : FormL2 ν) :
    siteMask S d =ᵐ[ν.prod Measure.count] fun z => if z.2 ∈ S then d z else 0 := by
  exact (Lp.memLp d).indicator
    (measurable_snd (Set.to_countable S).measurableSet) |>.coeFn_toLp

/-- The norm of the label projection is at most the norm of the full form. -/
theorem siteMask_norm (S : Set ι) (d : FormL2 ν) : ‖siteMask S d‖ ≤ ‖d‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have he : (siteMask S d : Config ι n × ι → _) =ᵐ[ν.prod Measure.count]
      (Prod.snd ⁻¹' S).indicator d := siteMask_ae S d
  rw [eLpNorm_congr_ae he]
  exact ENNReal.toReal_mono (ne_of_lt (Lp.memLp d).eLpNorm_lt_top)
    (eLpNorm_indicator_le _ (measurable_snd (Set.to_countable S).measurableSet))

open Classical in
/-- The weighted norm of an indicator weight is the ordinary L² norm of its projection. -/
theorem weighted_indicator (S : Set ι) (d : FormL2 ν) :
    rangeWeightedNorm (fun x => if x ∈ S then 1 else 0) d =
      ENNReal.ofReal ‖siteMask S d‖ := by
  rw [rangeWeightedNorm, Lp.norm_def,
    ENNReal.ofReal_toReal (ne_of_lt (Lp.memLp (siteMask S d)).eLpNorm_lt_top)]
  apply eLpNorm_congr_ae
  filter_upwards [siteMask_ae S d] with z hz
  by_cases h : z.2 ∈ S <;> simp [h, hz]

end SigmaModel.WaveLayer

