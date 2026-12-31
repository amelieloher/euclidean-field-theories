module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Averaging the drift in time and over the noise

Conditional Jensen and time integration as used in Step 4 of the proof of Proposition 5.15.
The time measure may have a density, so the inverse square root in the
drift estimate only needs a first moment.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Interval

private theorem measurable_rpow {A : Type*} [MeasurableSpace A] {f : A → ℝ≥0∞}
    (hf : Measurable f) (p : ℝ) : Measurable (fun x => f x ^ p) :=
  ENNReal.continuous_rpow_const.measurable.comp hf

public theorem average_bound {H R Ω : Type*}
    [MeasurableSpace H] [MeasurableSpace R] [MeasurableSpace Ω]
    {μ : Measure H} {ν : Measure R} {P : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure P]
    {p : ℝ} (hp : 1 ≤ p) {F : R × (H × Ω) → ℝ≥0∞} (hF : Measurable F)
    {C : ℝ≥0∞} (hC : ∀ᵐ r ∂ν, eLpNorm' (fun q => F (r,q)) p (μ.prod P) ≤ C) :
    eLpNorm' (fun h => ∫⁻ r, ∫⁻ ω, F (r,h,ω) ∂P ∂ν) p μ ≤ ν univ * C := by
  let m := ν univ
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  by_cases hm : m = 0
  · have hn : ν = 0 := Measure.measure_univ_eq_zero.mp hm
    simp [hn, eLpNorm'_eq_lintegral_enorm, hp₀]
  have hmt : m ≠ ⊤ := (measure_lt_top ν univ).ne
  let G (h : H) (q : R × Ω) := F (q.1,h,q.2)
  have hG : Measurable (Function.uncurry G) := hF.comp
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  have hg (h : H) : Measurable (G h) := hG.comp measurable_prodMk_left
  have hmP : (ν.prod P) univ = m := by
    calc
      _ = (ν.prod P) (univ ×ˢ univ) := by rw [univ_prod_univ]
      _ = m := by rw [Measure.prod_prod, measure_univ (μ := P), mul_one]
  have hj (h : H) : (∫⁻ r, ∫⁻ ω, F (r,h,ω) ∂P ∂ν) ^ p ≤
      m ^ (p-1) * (∫⁻ r, ∫⁻ ω, F (r,h,ω) ^ p ∂P ∂ν) := by
    have hh := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := ν.prod P)
      zero_lt_one hp (hg h).aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, div_one, ENNReal.rpow_one, hmP] at hh
    have hh' := ENNReal.rpow_le_rpow hh hp₀.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show 1 / p * p = 1 by field_simp, ENNReal.rpow_one,
      show (1 - 1 / p) * p = p - 1 by field_simp] at hh'
    rw [lintegral_prod _ (hg h).aemeasurable,
      lintegral_prod _ (measurable_rpow (hg h) p).aemeasurable, mul_comm] at hh'
    exact hh'
  let Ψ (h : H) (r : R) := ∫⁻ ω, F (r,h,ω) ^ p ∂P
  have hψ : Measurable (fun q : (H × R) × Ω => F (q.1.2,q.1.1,q.2) ^ p) :=
    measurable_rpow (hF.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))) p
  have hΨ : Measurable (Function.uncurry Ψ) := hψ.lintegral_prod_right'
  have hswap :
      (∫⁻ h, ∫⁻ r, Ψ h r ∂ν ∂μ) =
      ∫⁻ r, ∫⁻ q, F (r,q) ^ p ∂μ.prod P ∂ν := by
    rw [lintegral_lintegral_swap hΨ.aemeasurable]
    apply lintegral_congr
    intro r
    exact (lintegral_prod _ ((measurable_rpow (hF.comp measurable_prodMk_left) p).aemeasurable)).symm
  have hbound :
      (∫⁻ h, (∫⁻ r, ∫⁻ ω, F (r,h,ω) ∂P ∂ν) ^ p ∂μ) ≤ (m * C) ^ p := by
    calc
      _ ≤ ∫⁻ h, m ^ (p-1) * ∫⁻ r, Ψ h r ∂ν ∂μ := lintegral_mono hj
      _ = m ^ (p-1) * ∫⁻ r, ∫⁻ q, F (r,q) ^ p ∂μ.prod P ∂ν := by
        have hmψ : Measurable (fun h => ∫⁻ r, Ψ h r ∂ν) := hΨ.lintegral_prod_right'
        rw [lintegral_const_mul _ hmψ, hswap]
      _ ≤ m ^ (p-1) * (m * C ^ p) := by
        apply mul_le_mul_right
        calc
          _ ≤ ∫⁻ _r, C ^ p ∂ν := by
            apply lintegral_mono_ae
            filter_upwards [hC] with r hr
            have hnorm := lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := μ.prod P)
              (f := fun q => F (r,q)) hp₀
            simp only [enorm_eq_self] at hnorm
            rw [hnorm]
            exact ENNReal.rpow_le_rpow hr hp₀.le
          _ = _ := by rw [lintegral_const, mul_comm]
      _ = _ := by
        have he : m ^ (p-1) * m = m ^ p := by
          calc
            _ = m ^ (p-1) * m ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = _ := by rw [← ENNReal.rpow_add _ _ hm hmt, sub_add_cancel]
        rw [← mul_assoc, he, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
  rw [eLpNorm'_eq_lintegral_enorm]
  simp only [enorm_eq_self]
  refine (ENNReal.rpow_le_rpow hbound (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one]

end KPZ.Interval
