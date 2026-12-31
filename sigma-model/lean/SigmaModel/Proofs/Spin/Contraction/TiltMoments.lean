module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Ring.Basic

/-!
# Conditional moment estimates in SpinCentredContraction

L3445–L3449. Once the centered fluctuation divided by the chosen size
constant has moment at most the deterministic term's moment, the size
has moment bounded by the exact factor two.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory

/-- A deterministic bound plus a centered fluctuation with controlled moment. -/
theorem additive_deviation_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {p : ℕ} (hp : p ≠ 0)
    {A : ℝ} (hA : 0 ≤ A) (f η : X → ℝ)
    (hf : AEStronglyMeasurable f μ)
    (hη : Integrable (fun z => η z ^ p) μ)
    (hle : ∀ᵐ z ∂μ, 0 ≤ f z ∧ 0 ≤ η z ∧ f z ≤ A + η z)
    (hm : (∫ z, η z ^ p ∂μ) ≤ A ^ p) :
    Integrable (fun z => f z ^ p) μ ∧ (∫ z, f z ^ p ∂μ) ≤ (2 * A) ^ p := by
  let B : X → ℝ := fun z => 2 ^ (p - 1) * (A ^ p + η z ^ p)
  have hB : Integrable B μ := ((integrable_const _).add hη).const_mul _
  have hnorm : ∀ᵐ z ∂μ, ‖f z ^ p‖ ≤ B z := by
    filter_upwards [hle] with z hz
    rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
    exact (pow_le_pow_left₀ hz.1 hz.2.2 _).trans (add_pow_le hA hz.2.1 _)
  have hfi := hB.mono' (hf.pow p) hnorm
  refine ⟨hfi, (integral_mono_ae hfi hB ?_).trans ?_⟩
  · exact (hnorm.and hle).mono fun z hz => by
      simpa only [Pi.pow_apply, Real.norm_of_nonneg (pow_nonneg hz.2.1 _)] using hz.1
  · change (∫ z, 2 ^ (p - 1) * (A ^ p + η z ^ p) ∂μ) ≤ (2 * A) ^ p
    rw [integral_const_mul, integral_add (integrable_const _) hη]
    simp only [integral_const, probReal_univ, one_smul]
    refine (mul_le_mul_of_nonneg_left (add_le_add_right hm _) (by positivity)).trans_eq ?_
    have he : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)
    calc
      _ = (2 : ℝ) ^ (p - 1 + 1) * A ^ p := by rw [pow_succ]; ring
      _ = (2 * A) ^ p := by rw [he, mul_pow]

end SigmaModel.SpinContraction
