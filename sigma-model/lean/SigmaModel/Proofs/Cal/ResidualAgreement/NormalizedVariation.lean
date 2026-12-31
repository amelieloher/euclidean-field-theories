module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
import SigmaModel.Proofs.Point.FreeHeat.Density
import SigmaModel.Proofs.Bg.Laws.Tower.Density
import SigmaModel.Proofs.Gap.MixedInfluence.Domination

/-!
# Total variation of normalized weights

For CalResidualAgreement, P2:L4693–4697. A uniform bound on the difference of
exponents up to an additive constant controls variation, including a common wall weight.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalResidualAgreement

/-- Two normalizable laws whose densities differ by an exponential tilt with a
common nonnegative weight have variation at most twice the error after recentering. -/
theorem tv_normalize_weighted_exp {X : Type*} [MeasurableSpace X] (base : Measure X)
    (w : X → ℝ≥0∞) (F G : X → ℝ) {k e : ℝ} (he : 0 ≤ e)
    (h : ∀ᵐ x ∂base, w x ≠ 0 → |F x + k - G x| ≤ e)
    [IsProbabilityMeasure (normalize (base.withDensity fun x => w x * ENNReal.ofReal
      (Real.exp (F x))))]
    [IsProbabilityMeasure (normalize (base.withDensity fun x => w x * ENNReal.ofReal
      (Real.exp (G x))))] :
    Bg.tv (normalize (base.withDensity fun x => w x * ENNReal.ofReal (Real.exp (F x))))
      (normalize (base.withDensity fun x => w x * ENNReal.ofReal (Real.exp (G x)))) ≤
      ENNReal.ofReal (2 * e) := by
  let a := ENNReal.ofReal (Real.exp k)
  let c := ENNReal.ofReal (Real.exp e)
  let μ := base.withDensity fun x => w x * ENNReal.ofReal (Real.exp (F x))
  let ν := base.withDensity fun x => w x * ENNReal.ofReal (Real.exp (G x))
  let ρ := base.withDensity fun x => w x * ENNReal.ofReal (Real.exp (F x + k))
  have ha₀ : a ≠ 0 := by simp [a, Real.exp_pos]
  have hc₀ : c ≠ 0 := by simp [c, Real.exp_pos]
  have haT : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hcT : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hρ : ρ = a • μ := by
    rw [← withDensity_smul' _ _ haT]
    change base.withDensity (fun x => w x * ENNReal.ofReal (Real.exp (F x + k))) = _
    apply congrArg (base.withDensity)
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Real.exp_add, a,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  have hρν : ρ ≤ c • ν := by
    rw [← withDensity_smul' _ _ hcT]
    apply withDensity_mono
    filter_upwards [h] with x hx
    by_cases hw : w x = 0
    · simp [hw]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm c (w x)]
    apply mul_le_mul' le_rfl
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hx hw)).2]))
  have hνρ : ν ≤ c • ρ := by
    rw [← withDensity_smul' _ _ hcT]
    apply withDensity_mono
    filter_upwards [h] with x hx
    by_cases hw : w x = 0
    · simp [hw]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm c (w x)]
    apply mul_le_mul' le_rfl
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hx hw)).1]))
  have hνμ := FreeHeat.normalize_le_of_two_sided hc₀ hcT hνρ hρν
  rw [hρ, Bg.LawTower.normalize_smul _ ha₀ haT] at hνμ
  let d := Real.exp (-(2 * e))
  have hd : 0 ≤ d := (Real.exp_pos _).le
  have hd₁ : d ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdc : ENNReal.ofReal d * c ^ 2 = 1 := by
    simp only [d, c, pow_two, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [show -(2 * e) + (e + e) = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
  have hdom (A : Set X) : ENNReal.ofReal d * normalize ν A ≤ normalize μ A := by
    have ha := hνμ A
    rw [Measure.smul_apply, smul_eq_mul] at ha
    calc
      _ ≤ ENNReal.ofReal d * (c ^ 2 * normalize μ A) := mul_le_mul' le_rfl ha
      _ = _ := by rw [← mul_assoc, hdc, one_mul]
  refine (GapMixedInfluence.tv_le_of_ofReal_mul_le (normalize μ) (normalize ν) hd hd₁
    (fun A _ => hdom A)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hExp := Real.add_one_le_exp (-(2 * e))
  dsimp [d]
  linarith

/-- An integrable nonnegative density with positive integral normalizes to a probability. -/
theorem isProbabilityMeasure_normalize_ofReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {w : X → ℝ} (hw : Integrable w μ)
    (hn : 0 ≤ᵐ[μ] w) (hp : 0 < ∫ x, w x ∂μ) :
    IsProbabilityMeasure (normalize (μ.withDensity fun x => ENNReal.ofReal (w x))) := by
  have hmass : (μ.withDensity fun x => ENNReal.ofReal (w x)) Set.univ =
      ENNReal.ofReal (∫ x, w x ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hw hn]
  exact isProbabilityMeasure_normalize (by rw [hmass]; exact (ENNReal.ofReal_pos.mpr hp).ne')
    (by rw [hmass]; exact ENNReal.ofReal_ne_top)

end SigmaModel.CalResidualAgreement
