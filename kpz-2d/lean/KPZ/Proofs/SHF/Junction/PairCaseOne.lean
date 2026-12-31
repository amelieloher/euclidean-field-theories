module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import KPZ.Defs.Plane
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Theorem 3.1 of the SHF paper, Case 1: the cancellation

Case 1 of the proof of Theorem 3.1 (`paper-shf/sections/03-junction.tex`, Section 3.3):
with `k ≥ k⁰`, `k' ≥ k⁰` and `8πa ∫ (k⁰)² = 1`,
`8πa ∫ (k k' - (k⁰)²) ≤ 8πa (‖k⁰‖₂ (‖k - k⁰‖₂ + ‖k' - k⁰‖₂) + ‖k - k⁰‖₂ ‖k' - k⁰‖₂)`:
"The term `(k⁰)²` has cancelled the `-1`, and every term that is left contains a difference."
Here in `[0, ∞]`, as `8πa ∫ k k' ≤ 1 + …`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

/-- The Cauchy–Schwarz inequality in `[0, ∞]` with real bounds on the two squares. -/
public theorem lintegral_mul_le_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hfA : (∫⁻ x, f x ^ 2 ∂μ) ≤ ENNReal.ofReal (A ^ 2))
    (hgB : (∫⁻ x, g x ^ 2 ∂μ) ≤ ENNReal.ofReal (B ^ 2)) :
    (∫⁻ x, f x * g x ∂μ) ≤ ENNReal.ofReal (A * B) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [ENNReal.rpow_two] at h
  have hsq (C : ℝ) (hC : 0 ≤ C) : ENNReal.ofReal (C ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal C := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hC]
  refine (h.trans (mul_le_mul' (ENNReal.rpow_le_rpow hfA (by norm_num))
    (ENNReal.rpow_le_rpow hgB (by norm_num)))).trans_eq ?_
  rw [hsq A hA, hsq B hB, ← ENNReal.ofReal_mul hA]

/-- **The cancellation of Case 1.** If `p ≤ k`, `p ≤ k'`, `c ∫ p² = 1` with `c = 1/σ²`, and the
differences have `L²` norms at most `a`, `b`, then
`c ∫ k k' ≤ 1 + c (σ (a + b) + a b)`. -/
public theorem junction_case_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k k' p : X → ℝ≥0∞} (hk : Measurable k) (hk' : Measurable k') (hp : Measurable p)
    (hpk : ∀ u, p u ≤ k u) (hpk' : ∀ u, p u ≤ k' u) {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp2 : (∫⁻ u, p u ^ 2 ∂μ) = ENNReal.ofReal (σ ^ 2))
    (hδ : (∫⁻ u, (k u - p u) ^ 2 ∂μ) ≤ ENNReal.ofReal (a ^ 2))
    (hδ' : (∫⁻ u, (k' u - p u) ^ 2 ∂μ) ≤ ENNReal.ofReal (b ^ 2)) :
    ENNReal.ofReal (σ ^ 2)⁻¹ * (∫⁻ u, k u * k' u ∂μ) ≤
      1 + ENNReal.ofReal ((σ ^ 2)⁻¹ * (σ * (a + b) + a * b)) := by
  let δ (u : X) := k u - p u
  let δ' (u : X) := k' u - p u
  have hδm : Measurable δ := hk.sub hp
  have hδm' : Measurable δ' := hk'.sub hp
  have hsplit (u : X) : k u * k' u = p u * p u + p u * δ' u + δ u * p u + δ u * δ' u := by
    have e1 : k u = p u + δ u := (add_tsub_cancel_of_le (hpk u)).symm
    have e2 : k' u = p u + δ' u := (add_tsub_cancel_of_le (hpk' u)).symm
    rw [e1, e2]; ring
  simp_rw [hsplit]
  rw [lintegral_add_left (f := fun u => p u * p u + p u * δ' u + δ u * p u)
      (((hp.mul hp).add (hp.mul hδm')).add (hδm.mul hp)),
    lintegral_add_left (f := fun u => p u * p u + p u * δ' u) ((hp.mul hp).add (hp.mul hδm')),
    lintegral_add_left (f := fun u => p u * p u) (hp.mul hp)]
  have h1 : (∫⁻ u, p u * p u ∂μ) = ENNReal.ofReal (σ ^ 2) := by simpa only [sq] using hp2
  have hpσ : (∫⁻ u, p u ^ 2 ∂μ) ≤ ENNReal.ofReal (σ ^ 2) := hp2.le
  have h2 := lintegral_mul_le_of_sq hp.aemeasurable hδm'.aemeasurable hσ.le hb hpσ hδ'
  have h3 := lintegral_mul_le_of_sq hδm.aemeasurable hp.aemeasurable ha hσ.le hδ hpσ
  have h4 := lintegral_mul_le_of_sq hδm.aemeasurable hδm'.aemeasurable ha hb hδ hδ'
  rw [h1]
  have hc : 0 ≤ (σ ^ 2)⁻¹ := by positivity
  calc ENNReal.ofReal (σ ^ 2)⁻¹ * (ENNReal.ofReal (σ ^ 2) + (∫⁻ u, p u * δ' u ∂μ) +
        (∫⁻ u, δ u * p u ∂μ) + ∫⁻ u, δ u * δ' u ∂μ)
      ≤ ENNReal.ofReal (σ ^ 2)⁻¹ * (ENNReal.ofReal (σ ^ 2) + ENNReal.ofReal (σ * b) +
        ENNReal.ofReal (a * σ) + ENNReal.ofReal (a * b)) := by gcongr
    _ = 1 + ENNReal.ofReal ((σ ^ 2)⁻¹ * (σ * (a + b) + a * b)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      congr 1
      field_simp
      ring

end KPZ.SHF
