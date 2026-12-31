module

public import SigmaModel.Statements.Entropy.Exterior
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Explicit conditional densities for EntropyExteriorKernel, P2:L5314–5324. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem EntropyExteriorKernel.proof : EntropyExteriorKernel.Stmt := by
  intro W X _ _ ν base _ _ f hf hp hi _
  let Z (w : W) := ∫ x, f (w, x) ∂base
  have hZ (w : W) : 0 < Z w := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp (w, x)).le) (hi w)).2
    have hs : Function.support (fun x => f (w, x)) = Set.univ := by
      ext x
      simp [(hp (w, x)).ne']
    simp [hs]
  let F (p : W × X) := ENNReal.ofReal (f p)
  have hF : Measurable F := hf.ennreal_ofReal
  have hmass (w : W) : ENNReal.ofReal (Z w) = ∫⁻ x, F (w, x) ∂base :=
    ofReal_integral_eq_lintegral_ofReal (hi w) (Filter.Eventually.of_forall
      fun x => (hp (w, x)).le)
  have hm : Measurable (fun w => ENNReal.ofReal (Z w)) := by
    simp only [hmass]
    exact hF.lintegral_prod_right'
  let d (w : W) (x : X) := (ENNReal.ofReal (Z w))⁻¹ * F (w, x)
  have hd : Measurable (Function.uncurry d) := (hm.comp measurable_fst).inv.mul hF
  let κ := (Kernel.const W base).withDensity d
  have hk (w : W) : κ w = base.withDensity (d w) := by
    rw [Kernel.withDensity_apply _ hd, Kernel.const_apply]
  have he (w : W) (x : X) : d w x = ENNReal.ofReal (f (w, x) / Z w) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (hp (w, x)).le,
      ENNReal.ofReal_inv_of_pos (hZ w)]
    exact mul_comm _ _
  let : IsMarkovKernel κ := ⟨fun w => ⟨by
    rw [hk, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ x, (ENNReal.ofReal (Z w))⁻¹ * F (w, x) ∂base = 1
    have hFw : Measurable (fun x => F (w, x)) := hF.comp measurable_prodMk_left
    rw [lintegral_const_mul _ hFw, ← hmass,
      ENNReal.inv_mul_cancel (by simpa using hZ w) ENNReal.ofReal_ne_top]⟩⟩
  refine ⟨κ, inferInstance, fun w => by rw [hk]; congr 1; exact funext (he w), ?_⟩
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hF hg,
    Measure.lintegral_compProd hg, lintegral_prod _ (hF.mul hg).aemeasurable]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hg.lintegral_kernel_prod_right']
  refine lintegral_congr fun w => ?_
  change (∫⁻ x, F (w, x) * g (w, x) ∂base) =
    ENNReal.ofReal (Z w) * ∫⁻ x, g (w, x) ∂κ w
  have hg' : Measurable (fun x => g (w, x)) := hg.comp measurable_prodMk_left
  have hd' : Measurable (d w) := Measurable.of_uncurry_left hd
  rw [hk, lintegral_withDensity_eq_lintegral_mul _ hd' hg',
    ← lintegral_const_mul _ (hd'.mul hg')]
  refine lintegral_congr fun x => ?_
  change F (w, x) * g (w, x) =
    ENNReal.ofReal (Z w) * ((ENNReal.ofReal (Z w))⁻¹ * F (w, x) * g (w, x))
  rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by simpa using hZ w)
    ENNReal.ofReal_ne_top, one_mul]

end SigmaModel
