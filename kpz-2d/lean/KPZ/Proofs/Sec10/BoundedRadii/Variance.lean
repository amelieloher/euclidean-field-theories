module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-! A test of the future noise controls the average of the frozen-start variances. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.BoundedRadiiProof

public theorem variance_of_test {H Ω : Type} [MeasurableSpace H] [MeasurableSpace Ω]
    {μ : Measure H} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    {X : Ω → ℝ} {V L : H × Ω → ℝ} {F : H → ℝ} {b q : ℝ}
    (hV : Measurable V) (hV₂ : MemLp V 2 (μ.prod P))
    (hX : MemLp X 2 P) (hX₀ : ∫ ω, X ω ∂P = 0)
    (hX₂ : (∫ ω, X ω ^ 2 ∂P) ≤ b) (hb : 0 < b) (hq : 0 < q)
    (hvar : Integrable (fun h => Var[fun ω => V (h, ω); P]) μ)
    (hL : L =ᵐ[μ.prod P] fun p => V p - F p.1)
    (hXL : Integrable (fun p => X p.2 * L p) (μ.prod P))
    (htest : q ≤ ∫ p, X p.2 * L p ∂(μ.prod P)) :
    q ^ 2 / b ≤ ∫ h, Var[fun ω => V (h, ω); P] ∂μ := by
  let a := q / b
  have ha : 0 < a := div_pos hq hb
  have hXV : Integrable (fun p => X p.2 * V p) (μ.prod P) :=
    (hX.comp_measurePreserving measurePreserving_snd).integrable_mul hV₂
  have hcenter (f : Ω → ℝ) (hf : MemLp f 2 P) (m : ℝ) :
      (∫ ω, X ω * (f ω - m) ∂P) = ∫ ω, X ω * f ω ∂P := by
    simp_rw [mul_sub]
    have hi : Integrable (fun ω => X ω * f ω) P := hX.integrable_mul hf
    rw [integral_sub hi ((hX.integrable (by norm_num)).mul_const m),
      integral_mul_const, hX₀, zero_mul, sub_zero]
  have hVrow : ∀ᵐ h ∂μ, MemLp (fun ω => V (h, ω)) 2 P := by
    filter_upwards [hV₂.integrable_sq.prod_right_ae] with h hh
    exact (memLp_two_iff_integrable_sq
      (hV.comp measurable_prodMk_left).aestronglyMeasurable).2 hh
  have heq : (∫ p, X p.2 * L p ∂(μ.prod P)) =
      ∫ p, X p.2 * V p ∂(μ.prod P) := by
    rw [integral_prod _ hXL, integral_prod _ hXV]
    apply integral_congr_ae
    filter_upwards [hVrow, Measure.ae_ae_eq_curry_of_prod hL] with h hh he
    calc
      _ = ∫ ω, X ω * (V (h, ω) - F h) ∂P :=
        integral_congr_ae (he.mono fun ω hω => congrArg (X ω * ·) hω)
      _ = _ := hcenter _ hh _
  have hrow : ∀ᵐ h ∂μ, 2 * a * (∫ ω, X ω * V (h, ω) ∂P) ≤
      a ^ 2 * (∫ ω, X ω ^ 2 ∂P) + Var[fun ω => V (h, ω); P] := by
    filter_upwards [hVrow] with h hrow
    let f := fun ω => V (h, ω)
    let m := ∫ ω, f ω ∂P
    let g := fun ω => f ω - m
    have hg : MemLp g 2 P := hrow.sub (memLp_const m)
    have hcross : Integrable (fun ω => X ω * g ω) P := hX.integrable_mul hg
    have hi := integral_mono
      ((hcross.const_mul (2 * a)) : Integrable (fun ω => (2 * a) * (X ω * g ω)) P)
      ((hX.integrable_sq.const_mul (a ^ 2)).add hg.integrable_sq)
      (fun ω => show 2 * a * (X ω * g ω) ≤ a ^ 2 * X ω ^ 2 + g ω ^ 2 by
        nlinarith only [sq_nonneg (a * X ω - g ω)])
    simp only [Pi.add_apply] at hi
    rw [integral_add (hX.integrable_sq.const_mul (a ^ 2)) hg.integrable_sq,
      integral_const_mul, integral_const_mul, hcenter f hrow m,
      ← variance_eq_integral hrow.aemeasurable] at hi
    exact hi
  have hi := integral_mono_ae (hXV.integral_prod_left.const_mul (2 * a))
    ((integrable_const (a ^ 2 * (∫ ω, X ω ^ 2 ∂P))).add hvar) hrow
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, ← integral_prod _ hXV,
    integral_add (integrable_const _) hvar, integral_const, probReal_univ, one_smul,
    ← heq] at hi
  have h₁ := mul_le_mul_of_nonneg_left htest (show 0 ≤ 2 * a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hX₂ (sq_nonneg a)
  have ha' : a * b = q := div_mul_cancel₀ _ hb.ne'
  have he' : q ^ 2 / b = a * q := by dsimp only [a]; ring
  rw [he']
  nlinarith only [hi, h₁, h₂, congrArg (a * ·) ha']

end KPZ.BoundedRadiiProof
