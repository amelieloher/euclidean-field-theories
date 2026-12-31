module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Sec09a.LocalTest.TwoCuts
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The middle bridge under an exterior path weight

The disintegration in Step 1 of the proof of Lemma 9.10.
The exterior weighted law of the two positions supplies the mixing measure.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LocalTest

open Foundations.Measurability

/-- Under two exterior factors, a functional of the clamped middle piece can be integrated
by first integrating it against the free bridge between the two cut positions. -/
public theorem middleBridge_integral (s a b t : ℝ) (hsa : s < a) (hab : a < b) (hbt : b < t)
    (x y : Plane) (F G H : Path → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G)
    (hH : Measurable H) :
    let T := fun X : Path => ![X a, X b]
    let W := fun X => F (Path.clamp s a X) * H (Path.clamp b t X)
    let g := fun z : Fin 2 → Plane => ∫⁻ X, G X ∂bridge a b (z 0) (z 1)
    (∫⁻ X, W X * G (Path.clamp a b X) ∂bridge s t x y) =
      ∫⁻ z, g z ∂((bridge s t x y).withDensity W).map T := by
  dsimp only
  have hT : Measurable fun X : Path => ![X a, X b] := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact ContinuousMap.measurable_eval a
    · exact ContinuousMap.measurable_eval b
  have hz : Measurable (fun z : Fin 2 → Plane => (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hg₀ : Measurable (fun z : Plane × Plane => ∫⁻ X, G X ∂bridge a b z.1 z.2) := by
    simpa only [bridgeKernel_apply] using Measurable.lintegral_kernel (κ := bridgeKernel a b) hG
  have hg : Measurable (fun z : Fin 2 → Plane => ∫⁻ X, G X ∂bridge a b (z 0) (z 1)) :=
    hg₀.comp hz
  have hm (u w : ℝ) : Measurable (Path.clamp u w) :=
    ContinuousMap.measurable_iff_eval.2 fun z => ContinuousMap.measurable_eval (max u (min w z))
  have hW : Measurable (fun X => F (Path.clamp s a X) * H (Path.clamp b t X)) :=
    (hF.comp (hm s a)).mul
      (hH.comp (hm b t))
  have hgT : Measurable (fun X : Path => ∫⁻ Y, G Y ∂bridge a b (X a) (X b)) :=
    hg.comp hT
  rw [lintegral_map hg hT]
  change _ = ∫⁻ X, (∫⁻ Y, G Y ∂bridge a b (X a) (X b))
    ∂(bridge s t x y).withDensity (fun X => F (Path.clamp s a X) * H (Path.clamp b t X))
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hgT]
  simp only [Pi.mul_apply]
  have he := twoCut_integral s a b t hsa hab hbt x y F G H hF hG hH 1 measurable_const
  have he' := twoCut_integral s a b t hsa hab hbt x y F 1 H hF measurable_const hH _ hg
  simp only [Pi.one_apply, mul_one, lintegral_one, measure_univ] at he he'
  refine (lintegral_congr fun X => mul_right_comm _ _ _).trans (he.trans (Eq.trans ?_ he'.symm))
  exact lintegral_congr fun z => by ac_rfl

end KPZ.LocalTest
