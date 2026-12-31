module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Mixed moments of errors from separated time strips

The error on the earlier strip is measurable for the past of the later strip.
The pull-out property and the conditional mean bound then control the mixed moment.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Pull out the past variable and estimate the resulting product by its two
second moments, using a factor of the step length in the quadratic inequality. -/
public theorem flowWeak_error_correlation {past : MeasurableSpace Ω} (hle : past ≤ m)
    {f g K : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hk : MemLp K 2 P)
    (hfPast : AEStronglyMeasurable[past] f P) {M τ : ℝ} (hτ : 0 < τ)
    (hf₂ : (∫ ω, f ω ^ 2 ∂P) ≤ M * τ ^ 2) (hk₂ : (∫ ω, K ω ^ 2 ∂P) ≤ M)
    (hcond : ∀ᵐ ω ∂P, |condExp past P g ω| ≤ K ω * τ ^ (3 / 2 : ℝ)) :
    (∫ ω, f ω * g ω ∂P) ≤ M * τ * τ ^ (3 / 2 : ℝ) := by
  let c := τ ^ (3 / 2 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hτ _
  have hi := hf.integrable_mul hg
  have hp := condExp_mul_of_aestronglyMeasurable_left hfPast hi (hg.integrable (by norm_num))
  have hI : (∫ ω, f ω * g ω ∂P) = ∫ ω, f ω * condExp past P g ω ∂P := by
    exact (integral_condExp (μ := P) (f := f * g) hle).symm.trans (integral_congr_ae hp)
  have hi' : Integrable (fun ω => f ω * condExp past P g ω) P := integrable_condExp.congr hp
  have hfi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hki := (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).1 hk
  have hb : ∀ᵐ ω ∂P, f ω * condExp past P g ω ≤
      c * (f ω ^ 2 / τ + τ * K ω ^ 2) / 2 := by
    filter_upwards [hcond] with ω hω
    let x := f ω
    let y := condExp past P g ω
    let z := K ω
    change x * y ≤ c * (x ^ 2 / τ + τ * z ^ 2) / 2
    calc
      _ ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |x| * (z * c) := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
      _ ≤ _ := by
        have hsq := sq_nonneg (|x| - τ * z)
        rw [sub_sq, sq_abs, mul_pow] at hsq
        have h : |x| * z ≤ (x ^ 2 / τ + τ * z ^ 2) / 2 := by
          have hh : (x ^ 2 / τ + τ * z ^ 2) / 2 * (2 * τ) =
              x ^ 2 + τ ^ 2 * z ^ 2 := by field_simp
          apply (le_of_mul_le_mul_right ?_ (show 0 < 2 * τ by positivity))
          rw [hh]
          linarith only [hsq]
        calc
          _ = c * (|x| * z) := by ring
          _ ≤ c * ((x ^ 2 / τ + τ * z ^ 2) / 2) := mul_le_mul_of_nonneg_left h hc.le
          _ = _ := by ring
  rw [hI]
  refine (integral_mono_ae hi'
    ((((hfi.div_const τ).add (hki.const_mul τ)).const_mul c).div_const 2) hb).trans ?_
  rw [integral_div, integral_const_mul]
  simp only [Pi.add_apply, integral_add (hfi.div_const τ) (hki.const_mul τ),
    integral_div, integral_const_mul]
  have hτ' : M * τ ^ 2 / τ = M * τ := by field_simp
  have h := div_le_div_of_nonneg_right hf₂ hτ.le
  rw [hτ'] at h
  have hh := mul_le_mul_of_nonneg_left hk₂ hτ.le
  have hsum : (∫ ω, f ω ^ 2 ∂P) / τ + τ * (∫ ω, K ω ^ 2 ∂P) ≤ 2 * (M * τ) := by
    linarith only [h, hh]
  calc
    _ ≤ c * (2 * (M * τ)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc.le) (by norm_num)
    _ = _ := by dsimp only [c]; ring

end KPZ.Foundations
