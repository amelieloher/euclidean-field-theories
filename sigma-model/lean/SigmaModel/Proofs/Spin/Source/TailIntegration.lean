module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integrating errors on Gaussian tail events
L3472 and L3487. A polynomial remainder may be unbounded globally.
Its integral on a small exceptional event is controlled by its
second moment and the square root of the probability of that event.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- Cauchy–Schwarz on an exceptional event. -/
theorem integral_on_small_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ) (hfn : ∀ x, 0 ≤ f x)
    (bad : Set Ω) (hbad : MeasurableSet bad) :
    (∫ x in bad, f x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (μ bad).toReal := by
  let g := bad.indicator (fun _ : Ω => (1 : ℝ))
  have hg : MemLp g 2 μ := (memLp_const (1 : ℝ)).indicator hbad
  have hgn : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ bad <;> simp [g, hx]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all μ hfn) (ae_of_all μ hgn) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have he (x : Ω) : f x * g x = bad.indicator f x := by
    by_cases hx : x ∈ bad <;> simp [g, hx]
  simp_rw [he] at h
  rw [integral_indicator hbad] at h
  have hg' : (∫ x, g x ^ 2 ∂μ) = (μ bad).toReal := by
    have heq : (fun x => g x ^ 2) = g := by
      funext x
      by_cases hx : x ∈ bad <;> simp [g, hx]
    rw [heq]
    unfold g
    rw [integral_indicator hbad, setIntegral_const]
    simp
    rfl
  rwa [hg'] at h

end SigmaModel.SpinSource
