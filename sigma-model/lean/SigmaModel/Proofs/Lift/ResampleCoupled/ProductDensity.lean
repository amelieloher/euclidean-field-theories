module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Product density of independent block observations (L3830–L3842). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

/-- A finite product of nonnegative integrable densities has the product density. -/
theorem pi_withDensity_ofReal {I V : Type*} [Fintype I] [MeasurableSpace V]
    (μ : I → Measure V) [∀ i, SigmaFinite (μ i)] (f : I → V → ℝ)
    (hi : ∀ i, Integrable (f i) (μ i))
    (hn : ∀ i v, 0 ≤ f i v) :
    Measure.pi (fun i => (μ i).withDensity (fun v => ENNReal.ofReal (f i v))) =
      (Measure.pi μ).withDensity (fun v => ENNReal.ofReal (∏ i, f i (v i))) := by
  let ν i := (μ i).withDensity (fun v => ENNReal.ofReal (f i v))
  let (i : I) : IsFiniteMeasure (ν i) :=
    isFiniteMeasure_withDensity_ofReal (hi i).hasFiniteIntegral
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod
    (fun i => (hi i).restrict)) (.of_forall fun v => Finset.prod_nonneg fun i _ => hn i (v i)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun v => hn i v]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hi i).restrict (.of_forall (hn i))]

end SigmaModel.ResampleCoupled
