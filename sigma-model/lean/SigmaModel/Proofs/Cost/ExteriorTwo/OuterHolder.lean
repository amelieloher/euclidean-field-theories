module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Hölder for the exterior coefficient and the two-label budget (L4862–L4865). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostExteriorTwo

private theorem holderTriple_real {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p⁻¹ + q⁻¹ = r⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le)
      (inv_nonneg.mpr hq.le), h]

private theorem eLpNorm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => f x ^ 2) (ENNReal.ofReal (p / 2)) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ 2 := by
  have h := eLpNorm_norm_rpow f hf (show 0 < (2 : ℝ) by norm_num)
    (p := ENNReal.ofReal (p / 2))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p / 2), div_mul_cancel₀ _ (by norm_num)] at h
  have he : (fun x => ‖f x‖ ^ (2 : ℝ)) = fun x => f x ^ 2 := by
    funext x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [he, ENNReal.rpow_two] at h
  exact h

/-- Three-factor Hölder in the exponents of L4865. -/
theorem exterior_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m q s B : ℝ} (hm : 1 < m) (hq : 0 < q) (hs : 0 < s)
    (hr : 2 / q + 2 / s = m⁻¹) (hB : 0 ≤ B)
    (v a b : Ω → ℝ) (_hv : Measurable v) (hva : ∀ x, 0 ≤ v x)
    (hvn : eLpNorm v (ENNReal.ofReal (m / (m - 1))) μ ≤ 1)
    (ha : MemLp a (ENNReal.ofReal q) μ) (hb : MemLp b (ENNReal.ofReal s) μ)
    (hbn : eLpNorm b (ENNReal.ofReal s) μ ≤ ENNReal.ofReal B) :
    Integrable (fun x => a x ^ 2 * b x ^ 2) μ ∧
      Integrable (fun x => v x * (a x ^ 2 * b x ^ 2)) μ ∧
      (∫ x, v x * (a x ^ 2 * b x ^ 2) ∂μ) ≤ (lpNorm a (ENNReal.ofReal q) μ) ^ 2 * B ^ 2 := by
  have hm' : 0 < m := by linarith
  have hm₀ : 0 < m - 1 := by linarith
  have hmc : 0 < m / (m - 1) := div_pos hm' hm₀
  let p₁ := ENNReal.ofReal (m / (m - 1))
  let p₂ := ENNReal.ofReal (q / 2)
  let p₃ := ENNReal.ofReal (s / 2)
  let r := ENNReal.ofReal m
  have h₁ : (m / (m - 1))⁻¹ + m⁻¹ = (1 : ℝ)⁻¹ := by
    field_simp
    ring
  have h₂ : (q / 2)⁻¹ + (s / 2)⁻¹ = m⁻¹ := by
    simpa only [inv_div] using hr
  let : ENNReal.HolderTriple p₂ p₃ r := holderTriple_real (by positivity) (by positivity) hm' h₂
  let : ENNReal.HolderTriple p₁ r 1 := by
    simpa only [ENNReal.ofReal_one] using holderTriple_real hmc hm' zero_lt_one h₁
  have hsqA := eLpNorm_sq ha.aestronglyMeasurable hq
  have hsqB := eLpNorm_sq hb.aestronglyMeasurable hs
  have hA : MemLp (fun x => a x ^ 2) p₂ μ := by
    change eLpNorm (fun x => a x ^ 2) p₂ μ < ⊤
    rw [hsqA]
    exact ENNReal.pow_lt_top ha.eLpNorm_lt_top
  have hB' : MemLp (fun x => b x ^ 2) p₃ μ := by
    change eLpNorm (fun x => b x ^ 2) p₃ μ < ⊤
    rw [hsqB]
    exact ENNReal.pow_lt_top hb.eLpNorm_lt_top
  have hc : MemLp (fun x => a x ^ 2 * b x ^ 2) r μ := hA.mul hB'
  have hV : MemLp v p₁ μ := hvn.trans_lt (by simp)
  have hfin : MemLp (fun x => v x * (a x ^ 2 * b x ^ 2)) 1 μ := hV.mul hc
  have hmle : 1 ≤ r := ENNReal.one_le_ofReal.mpr hm.le
  have hci : Integrable (fun x => a x ^ 2 * b x ^ 2) μ :=
    (memLp_one_iff_integrable).mp (hc.mono_exponent hmle)
  refine ⟨hci, (memLp_one_iff_integrable).mp hfin, ?_⟩
  have hnorm : eLpNorm (fun x => v x * (a x ^ 2 * b x ^ 2)) 1 μ ≤
      eLpNorm a (ENNReal.ofReal q) μ ^ 2 * ENNReal.ofReal B ^ 2 := by
    have h₁ := eLpNorm_smul_le_mul_eLpNorm (φ := v)
      (f := fun x => a x ^ 2 * b x ^ 2) (p := p₁) (q := r) (r := 1)
      hV.aestronglyMeasurable hc.aestronglyMeasurable
    have h₂ := eLpNorm_smul_le_mul_eLpNorm (φ := fun x => a x ^ 2)
      (f := fun x => b x ^ 2) (p := p₂) (q := p₃) (r := r)
      hA.aestronglyMeasurable hB'.aestronglyMeasurable
    change eLpNorm (fun x => v x * (a x ^ 2 * b x ^ 2)) 1 μ ≤ _ at h₁
    change eLpNorm (fun x => a x ^ 2 * b x ^ 2) r μ ≤ _ at h₂
    refine h₁.trans ((mul_le_mul' hvn h₂).trans ?_)
    rw [one_mul, hsqA, hsqB]
    exact mul_le_mul_right (pow_le_pow_left' hbn 2) _
  have hnonneg : ∀ x, 0 ≤ v x * (a x ^ 2 * b x ^ 2) := fun x =>
    mul_nonneg (hva x) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have heq : ENNReal.ofReal (∫ x, v x * (a x ^ 2 * b x ^ 2) ∂μ) =
      eLpNorm (fun x => v x * (a x ^ 2 * b x ^ 2)) 1 μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp hfin)
      (Filter.Eventually.of_forall hnonneg),
      eLpNorm_one_eq_lintegral_enorm hfin.aestronglyMeasurable]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun x =>
      (Real.enorm_eq_ofReal (hnonneg x)).symm)
  rw [← heq] at hnorm
  have hnorm' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ha.eLpNorm_ne_top) (ENNReal.pow_ne_top
      ENNReal.ofReal_ne_top)) hnorm
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hnonneg), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ← toReal_eLpNorm, ENNReal.toReal_ofReal hB] using hnorm'

end SigmaModel.CostExteriorTwo


