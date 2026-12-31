module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Proofs.Point.Dissipation.LabelMultiplier

/-! Comparing the array form multiplier with the label-counting norm, L7452 and L7488.
The norm identity adapts Dissipation/Propagation.lean in this repository. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.RangeOffSupport

open FormCalc RangeDissipationTools

/-- The array multiplier has exactly the weighted label-counting norm. -/
theorem rangeWeightedNorm_eq {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (J : FormSp ℂ μ 1 →ₗᵢ[ℂ] FormL2 μ)
    (hJ : ∀ V, ∀ᵐ z ∂μ.prod Measure.count, ∀ i,
      J V z i = V.val z.1 (fun _ => (z.2, i))) (w : ι → ℝ) (V : FormSp ℂ μ 1) :
    rangeWeightedNorm w (J V) = ENNReal.ofReal ‖weightMap w V‖ := by
  have hw := (Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := (Measure.count : Measure ι))).ae (weightMap_ae w V)
  have he : (fun z : Config ι n × ι => w z.2 • J V z) =ᵐ[μ.prod Measure.count]
      J (weightMap w V) := by
    filter_upwards [hw, hJ V, hJ (weightMap w V)] with z hw hV hW
    apply PiLp.ext
    intro i
    rw [hW i, hw (fun _ => (z.2, i))]
    change (w z.2 : ℂ) * J V z i = _
    rw [hV i]
    rfl
  rw [rangeWeightedNorm, eLpNorm_congr_ae he, ← J.norm_map (weightMap w V),
    Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- A cutoff vanishing on the support of a gradient annihilates that gradient. -/
theorem weightMap_eq_zero_of_supported {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (J : FormSp ℂ μ 1 →ₗᵢ[ℂ] FormL2 μ)
    (hJ : ∀ V, ∀ᵐ z ∂μ.prod Measure.count, ∀ i,
      J V z i = V.val z.1 (fun _ => (z.2, i))) (B : Finset ι) (χ : ι → ℝ)
    (hχ : ∀ x ∈ B, χ x = 0) (V : FormSp ℂ μ 1)
    (hV : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ B → J V z = 0) :
    weightMap χ V = 0 := by
  have hzero : rangeWeightedNorm χ (J V) = 0 := by
    unfold rangeWeightedNorm
    have he : (fun z : Config ι n × ι => χ z.2 • J V z) =ᵐ[μ.prod Measure.count] 0 := by
      filter_upwards [hV] with z hz
      by_cases h : z.2 ∈ B
      · simp [hχ _ h]
      · simp [hz h]
    rw [eLpNorm_congr_ae he]
    simp
  rw [rangeWeightedNorm_eq J hJ] at hzero
  exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hzero) (norm_nonneg _))

end SigmaModel.RangeOffSupport
