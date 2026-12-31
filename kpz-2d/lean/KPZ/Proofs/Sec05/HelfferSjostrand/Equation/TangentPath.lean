module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The exponential of the difference of two heights

In the tangent equation underlying (2.4), the noise cancels in the difference of the
two integrated height equations. The exponential of this difference has an ordinary
time derivative at positive times.
-/

open Filter MeasureTheory Set
open scoped Topology Interval

namespace KPZ.HelfferSjostrand.Equation

/-- The chain rule for the exponential of the difference of two solutions of (2.2) driven by the
same noise. -/
public theorem exp_difference_increment {U K : ℝ → ℝ}
    (hK : ContinuousOn K (Ioi 0))
    (hU : ∀ s t, 0 < s → 0 < t → U t = U s + ∫ q in s..t, K q)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Real.exp (U t) - Real.exp (U s) = ∫ q in s..t, Real.exp (U q) * K q := by
  have hderiv (q : ℝ) (hq : 0 < q) : HasDerivAt U (K q) q := by
    have hc := hK.continuousAt (Ioi_mem_nhds hq)
    have h := (intervalIntegral.integral_hasDerivAt_right (a := q)
      (b := q) (IntervalIntegrable.refl (f := K))
      (hK.stronglyMeasurableAtFilter isOpen_Ioi q hq) hc).const_add (U q)
    exact h.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hq) fun r hr => hU q r hq hr)
  have hc : ContinuousOn U (Ioi 0) :=
    fun q hq => (hderiv q hq).continuousAt.continuousWithinAt
  have hsub : [[s, t]] ⊆ Ioi (0 : ℝ) := fun _ h => (lt_min hs ht).trans_le h.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q hq => (hderiv q (hsub hq)).exp)
    ((Real.continuous_exp.comp_continuousOn hc).mul hK |>.mono hsub |>.intervalIntegrable)).symm

end KPZ.HelfferSjostrand.Equation
