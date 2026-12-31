module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7b.Ord24.AverageAtZero
import Phi44.Proofs.S7b.Ord24.TaylorDescent

/-!
# The quartic tensor before and after averaging

The average of the fourth derivative differs from its value at zero
by an envelope at the original rate, as needed in paper line 1493.
-/

open MeasureTheory Finset
open scoped ContDiff

namespace Phi44.Proofs.Ord24

variable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]

/-- A fifth-derivative envelope controls the averaged quartic remainder.
Uniform exponential moments are used at exponent two. -/
public theorem quarticAverage {F : TorusField N → ℝ} (hF : HasBoundedHigherDerivs F)
    {r a B : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (h₅ : ∀ z ys, |derivEntry 5 F z ys| ≤ a * envGrowth r w ys z)
    (hm : ∀ x, Integrable (fun z => Real.exp (2 * |z x|)) μ ∧
      (∫ z, Real.exp (2 * |z x|) ∂μ) ≤ B) (ys : Fin 4 → TorusSite N) :
    |(∫ z, derivEntry 4 F z ys ∂μ) - derivEntry 4 F 0 ys| ≤
      (2 * B * (convexExpMass r) ^ 2) * a * env r w ys := by
  let G := fun z => derivEntry 4 F z ys
  have hG : Integrable G μ := by
    obtain ⟨C, hC⟩ := hF.bounded 4 (by decide)
    let e : Fin 4 → TorusField N := fun i => Pi.single (ys i) 1
    have hcont : Continuous G :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ e).continuous.comp
        (hF.contDiff.continuous_iteratedFDeriv (by simp))
    exact (integrable_const (C * ∏ i, ‖e i‖)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ((iteratedFDeriv ℝ 4 F z).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hC z) (prod_nonneg fun _ _ => norm_nonneg _)))
  have hmass : 0 ≤ convexExpMass r :=
    (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (convex_sum_exp r hr (0 : TorusSite N))
  have hTaylor (z : TorusField N) : |G z - G 0| ≤ a * (2 * convexExpMass r) * envGrowth r w ys ((2 : ℝ) • z) := by
    have H := taylorDescent hF.contDiff (n := 1) (by norm_num) ha (convex_sum_exp r hr) hw
      (fun z xs => by simpa only [one_smul] using h₅ z xs) z ys
    simpa only [G, one_add_one_eq_two] using H
  have he := averageAtZero (mul_nonneg ha (mul_nonneg (by norm_num) hmass)) (by norm_num) hr hw ys
    (hG.sub (integrable_const (G 0))) hTaylor (fun x => (hm x).1) (fun x => (hm x).2)
  change |∫ z, G z - G 0 ∂μ| ≤ _ at he
  rw [integral_sub hG (integrable_const (G 0)), integral_const] at he
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at he
  refine he.trans_eq ?_
  ring

end Phi44.Proofs.Ord24
