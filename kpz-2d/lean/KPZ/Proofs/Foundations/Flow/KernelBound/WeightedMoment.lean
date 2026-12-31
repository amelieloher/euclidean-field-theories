module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moments under averaging with a deterministic majorant

A finite mass density absorbs the lattice decay. Hölder's inequality bounds the
moment of the average in terms of the uniform moment of the normalized integrand.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.KernelProof

variable {B Ω : Type*} [MeasurableSpace B] [MeasurableSpace Ω]
variable {μ : Measure B} {P : Measure Ω} [SigmaFinite μ] [SigmaFinite P]

private theorem pow_lintegral_le {ν : Measure B} {f : B → ℝ≥0∞}
    (hf : Measurable f) {p : ℕ} (hp : 1 ≤ p) :
    (∫⁻ b, f b ∂ν) ^ p ≤ ν Set.univ ^ (p - 1) * (∫⁻ b, f b ^ p ∂ν) := by
  let a := (p : ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (by exact_mod_cast zero_lt_one.trans_le hp)
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (f := fun _ => 1)
    (g := fun b => f b ^ p) aemeasurable_const (hf.pow_const p).aemeasurable
    (sub_nonneg.mpr ha1) ha.le (sub_add_cancel 1 a)
  have hh (b : B) : (f b ^ p) ^ a = f b := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (p : ℝ) * a = 1 from mul_inv_cancel₀ (by positivity), ENNReal.rpow_one]
  simp only [ENNReal.one_rpow, hh, one_mul, lintegral_one] at h
  have hh' := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ (p : ℝ))
  rw [ENNReal.rpow_natCast, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show a * (p : ℝ) = 1 from inv_mul_cancel₀ (by positivity), ENNReal.rpow_one,
    show (1 - a) * (p : ℝ) = ((p - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hp, sub_mul, one_mul, inv_mul_cancel₀ (by positivity : (p : ℝ) ≠ 0)]
      rw [Nat.cast_one],
    ENNReal.rpow_natCast] at hh'
  exact hh'

/-- The expected power of a nonnegative weighted average is controlled by the
mass of the weights and a uniform bound on the moments of its sections. -/
theorem lintegral_pow_weighted_average_le {w : B → ℝ≥0∞} (hw : Measurable w)
    {F : Ω × B → ℝ≥0∞} (hF : Measurable F) {p : ℕ} (hp : 1 ≤ p)
    {M S : ℝ≥0∞} (hS : (∫⁻ b, w b ∂μ) ≤ S)
    (hM : ∀ b, (∫⁻ ω, F (ω, b) ^ p ∂P) ≤ M) :
    (∫⁻ ω, (∫⁻ b, w b * F (ω, b) ∂μ) ^ p ∂P) ≤ S ^ p * M := by
  let ν := μ.withDensity w
  have hν : ν Set.univ = ∫⁻ b, w b ∂μ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpow (ω : Ω) : Measurable (fun b => F (ω, b) ^ p) :=
    (hF.comp (measurable_prodMk_left (x := ω))).pow_const _
  have hs (ω : Ω) : (∫⁻ b, w b * F (ω, b) ∂μ) ^ p ≤
      S ^ (p - 1) * ∫⁻ b, w b * F (ω, b) ^ p ∂μ := by
    have h₁ := lintegral_withDensity_eq_lintegral_mul μ hw
      (hF.comp (measurable_prodMk_left (x := ω)))
    have h₂ := lintegral_withDensity_eq_lintegral_mul μ hw (hpow ω)
    simp only [Pi.mul_apply, Function.comp_apply] at h₁ h₂
    rw [← h₁, ← h₂]
    refine (pow_lintegral_le (hF.comp (measurable_prodMk_left (x := ω))) hp).trans ?_
    exact mul_le_mul' (pow_le_pow_left' (hν.trans_le hS) _) le_rfl
  have hW : Measurable (fun q : Ω × B => w q.2 * F q ^ p) :=
    (hw.comp measurable_snd).mul (hF.pow_const _)
  calc
    _ ≤ ∫⁻ ω, S ^ (p - 1) * (∫⁻ b, w b * F (ω, b) ^ p ∂μ) ∂P := lintegral_mono hs
    _ = S ^ (p - 1) * (∫⁻ b, w b * (∫⁻ ω, F (ω, b) ^ p ∂P) ∂μ) := by
      rw [lintegral_const_mul _ hW.lintegral_prod_right']
      congr 1
      rw [lintegral_lintegral_swap (f := fun ω b => w b * F (ω, b) ^ p) hW.aemeasurable]
      congr 1
      funext b
      exact lintegral_const_mul _ ((hF.comp measurable_prodMk_right).pow_const _)
    _ ≤ S ^ (p - 1) * (∫⁻ b, w b * M ∂μ) :=
      mul_le_mul' le_rfl (lintegral_mono fun b => mul_le_mul' le_rfl (hM b))
    _ ≤ _ := by
      rw [lintegral_mul_const _ hw, ← mul_assoc]
      calc
        _ ≤ (S ^ (p - 1) * S) * M := mul_le_mul' (mul_le_mul' le_rfl hS) le_rfl
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hp]

end KPZ.Foundations.KernelProof
