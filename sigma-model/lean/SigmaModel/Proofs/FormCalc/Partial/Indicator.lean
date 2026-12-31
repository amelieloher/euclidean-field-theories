module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Restriction of an L² class to a measurable set

The contraction used for the partial gradient of L7400–L7407.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure X}

/-- Multiplication by the indicator of a measurable set, as a continuous linear map on L². -/
noncomputable def lpIndicator (A : Set X) (hA : MeasurableSet A) :
    Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  let hmem (d : Lp E 2 μ) := (Lp.memLp d).indicator hA
  LinearMap.mkContinuous
    { toFun := fun d => (hmem d).toLp _
      map_add' := fun d e => by
        apply Lp.ext
        filter_upwards [(hmem (d + e)).coeFn_toLp, (hmem d).coeFn_toLp, (hmem e).coeFn_toLp,
          Lp.coeFn_add d e, Lp.coeFn_add ((hmem d).toLp _) ((hmem e).toLp _)]
          with z hz hd he hde hsum
        rw [hz, hsum, Pi.add_apply, hd, he]
        by_cases h : z ∈ A
        · simpa only [Set.indicator_of_mem h, Pi.add_apply] using hde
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
        (eLpNorm_indicator_le _ hA))

/-- Representative of the restriction of an L² class. -/
theorem lpIndicator_ae (A : Set X) (hA : MeasurableSet A) (d : Lp E 2 μ) :
    lpIndicator A hA d =ᵐ[μ] A.indicator d :=
  ((Lp.memLp d).indicator hA).coeFn_toLp

end SigmaModel
