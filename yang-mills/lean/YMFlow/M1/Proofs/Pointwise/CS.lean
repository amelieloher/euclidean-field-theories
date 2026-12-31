module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.IntegrableOn

public section

open MeasureTheory

namespace YMFlow.M1.Pointwise

variable {α : Type} [MeasurableSpace α]

/-- A weighted Cauchy–Schwarz inequality for the second derivative of `∫ φ`:
if `q φ ≥ p² - κ φ²` pointwise, then `(∫ q)(∫ φ) ≥ (∫ p)² - κ (∫ φ)²`. -/
theorem integral_cs (P : Measure α) [IsProbabilityMeasure P] {φ p q : α → ℝ}
    (hφ : AEStronglyMeasurable φ P) (hp : AEStronglyMeasurable p P)
    (hq : AEStronglyMeasurable q P) {δ Bφ Bp Bq κ : ℝ} (hδ : 0 < δ)
    (hφ1 : ∀ x, δ ≤ φ x) (hφ2 : ∀ x, φ x ≤ Bφ) (hp1 : ∀ x, |p x| ≤ Bp) (hq1 : ∀ x, |q x| ≤ Bq)
    (h : ∀ x, p x ^ 2 - κ * φ x ^ 2 ≤ q x * φ x) :
    (∫ x, p x ∂P) ^ 2 - κ * (∫ x, φ x ∂P) ^ 2 ≤ (∫ x, q x ∂P) * ∫ x, φ x ∂P := by
  have hφpos : ∀ x, 0 < φ x := fun x => hδ.trans_le (hφ1 x)
  have hφi : Integrable φ P := Integrable.of_bound hφ Bφ (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (hφpos x)]; exact hφ2 x)
  have hpi : Integrable p P := Integrable.of_bound hp Bp (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hp1 x)
  have hqi : Integrable q P := Integrable.of_bound hq Bq (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hq1 x)
  set r : α → ℝ := fun x => p x ^ 2 / φ x with hr
  have hφinv : AEStronglyMeasurable (fun x => (φ x)⁻¹) P := by
    have hc : Continuous fun t : ℝ => (max t δ)⁻¹ :=
      (continuous_id.max continuous_const).inv₀ fun t => (lt_max_of_lt_right hδ).ne'
    refine (hc.comp_aestronglyMeasurable hφ).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [max_eq_left (hφ1 x)]
  have hrm : AEStronglyMeasurable r P := by
    refine ((hp.pow 2).mul hφinv).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [hr, div_eq_mul_inv]
  have hri : Integrable r P := by
    refine Integrable.of_bound hrm (Bp ^ 2 / δ) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, hr]
    simp only
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hφpos x).le)]
    calc p x ^ 2 / φ x ≤ Bp ^ 2 / φ x := by
          apply div_le_div_of_nonneg_right _ (hφpos x).le
          rw [← sq_abs (p x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hp1 x) 2
      _ ≤ Bp ^ 2 / δ := div_le_div_of_nonneg_left (sq_nonneg _) hδ (hφ1 x)
  have hm0 : δ ≤ ∫ x, φ x ∂P := by
    have := integral_mono (integrable_const δ) hφi hφ1
    simpa using this
  set m0 := ∫ x, φ x ∂P with hm0d
  set m1 := ∫ x, p x ∂P with hm1d
  have hm0pos : 0 < m0 := hδ.trans_le hm0
  -- the lower bound on `∫ q`
  have h1 : ∫ x, r x ∂P - κ * m0 ≤ ∫ x, q x ∂P := by
    have hpt : ∀ x, r x - κ * φ x ≤ q x := fun x => by
      have := h x
      rw [hr]; simp only
      rw [div_sub' (hφpos x).ne']
      rw [div_le_iff₀ (hφpos x)]
      nlinarith
    have := integral_mono (f := fun x => r x - κ * φ x) (hri.sub (hφi.const_mul κ)) hqi hpt
    rwa [integral_sub hri (hφi.const_mul κ), integral_const_mul] at this
  -- Cauchy–Schwarz
  have h2 : m1 ^ 2 / m0 ≤ ∫ x, r x ∂P := by
    set c := m1 / m0 with hc
    have hnn : ∀ x, 0 ≤ r x - 2 * c * p x + c ^ 2 * φ x := fun x => by
      have : r x - 2 * c * p x + c ^ 2 * φ x = (p x - c * φ x) ^ 2 / φ x := by
        have hne : φ x ≠ 0 := (hφpos x).ne'
        rw [hr]; simp only; field_simp; ring
      rw [this]; exact div_nonneg (sq_nonneg _) (hφpos x).le
    have := integral_nonneg (μ := P) (f := fun x => r x - 2 * c * p x + c ^ 2 * φ x) hnn
    have i1 : Integrable (fun x => r x - 2 * c * p x) P := hri.sub (hpi.const_mul (2 * c))
    have i2 : Integrable (fun x => c ^ 2 * φ x) P := hφi.const_mul (c ^ 2)
    have i3 : Integrable (fun x => 2 * c * p x) P := hpi.const_mul (2 * c)
    rw [integral_add i1 i2, integral_sub hri i3, integral_const_mul, integral_const_mul] at this
    have e : 2 * c * m1 = 2 * (m1 ^ 2 / m0) := by rw [hc]; ring
    have e2 : c ^ 2 * m0 = m1 ^ 2 / m0 := by rw [hc]; field_simp
    rw [e, e2] at this
    linarith
  have h3 : m1 ^ 2 ≤ m0 * ∫ x, r x ∂P := by
    have := mul_le_mul_of_nonneg_left h2 hm0pos.le
    rwa [mul_div_cancel₀ _ hm0pos.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 hm0pos.le]

end YMFlow.M1.Pointwise
