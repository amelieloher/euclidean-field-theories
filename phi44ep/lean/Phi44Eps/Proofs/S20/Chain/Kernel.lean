module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional means given by a kernel

Paper `paper/phi44eps.tex`, lines 8681 and 8901. `condExp_compProd`: if `V` has the law `κ_w` given `W = w`, then `E[F(W,V) | W] = ∫ F(W,v) κ_W(dv)`. No topology on the values of `W` and `V` is needed, so that `V` may be a path of
observations. `condExp_indep` is the case in which `V` is independent of `W`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerChainPath

variable {Ω W V : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace V] {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → W} {v : Ω → V}

theorem condExp_compProd {κ : Kernel W V} [IsMarkovKernel κ] (hw : Measurable w) (hv : Measurable v) (h : P.map (fun ω => (w ω, v ω)) = P.map w ⊗ₘ κ) {F : W × V → ℝ}
    (hF : Measurable F) (hi : Integrable (fun ω => F (w ω, v ω)) P) :
    P[fun ω => F (w ω, v ω) | MeasurableSpace.comap w inferInstance] =ᵐ[P] fun ω => ∫ y, F (w ω, y) ∂κ (w ω) := by
  have hPw : IsProbabilityMeasure (P.map w) := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  have hc : Integrable F (P.map w ⊗ₘ κ) := by
    rw [← h]
    exact (integrable_map_measure hF.aestronglyMeasurable (hw.prodMk hv).aemeasurable).2 hi
  have hm : StronglyMeasurable fun x => ∫ y, F (x, y) ∂κ x := hF.stronglyMeasurable.integral_kernel_prod_right'
  have hI : Integrable (fun x => ∫ y, F (x, y) ∂κ x) (P.map w) := by
    have h2 := hc
    rw [Measure.compProd] at h2
    simpa using h2.integral_compProd
  have hI' : Integrable (fun ω => ∫ y, F (w ω, y) ∂κ (w ω)) P := (integrable_map_measure hm.aestronglyMeasurable hw.aemeasurable).1 hI
  refine (ae_eq_condExp_of_forall_setIntegral_eq hw.comap_le hi (fun s _ _ => hI'.integrableOn) (fun s hs _ => ?_)
    (hm.comp_measurable (comap_measurable w)).aestronglyMeasurable).symm
  obtain ⟨t, ht, rfl⟩ := hs
  have h1 := Measure.setIntegral_compProd ht MeasurableSet.univ hc.integrableOn
  rw [← h, setIntegral_map (ht.prod MeasurableSet.univ) hF.aestronglyMeasurable (hw.prodMk hv).aemeasurable] at h1
  rw [← setIntegral_map ht hm.aestronglyMeasurable hw.aemeasurable]
  simp only [Measure.restrict_univ] at h1
  rw [← h1]
  congr 2
  ext ω
  simp

/-- The case of an independent variable. -/
theorem condExp_indep (hw : Measurable w) (hv : Measurable v) (h : IndepFun w v P) {F : W × V → ℝ} (hF : Measurable F) (hi : Integrable (fun ω => F (w ω, v ω)) P) :
    P[fun ω => F (w ω, v ω) | MeasurableSpace.comap w inferInstance] =ᵐ[P] fun ω => ∫ y, F (w ω, y) ∂P.map v := by
  have hPv : IsProbabilityMeasure (P.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  refine condExp_compProd (κ := Kernel.const W (P.map v)) hw hv ?_ hF hi
  rw [Measure.compProd_const, h.map_prod_eq_prod_map_map hw.aemeasurable hv.aemeasurable]

/-- If `y` has the law `κ_w` given `w`, and `z` is independent of `(y,w)`, then `(y,z)` has the law `κ_w ⊗ law(z)` given `w`. -/
theorem map_prod_indep {E G : Type*} [MeasurableSpace E] [MeasurableSpace G] {κ : Kernel W E} [IsMarkovKernel κ] {y : Ω → E} {z : Ω → G} (hw : Measurable w)
    (hy : Measurable y) (hz : Measurable z) (h : P.map (fun ω => (w ω, y ω)) = P.map w ⊗ₘ κ) (hi : IndepFun (fun ω => (w ω, y ω)) z P) :
    P.map (fun ω => (w ω, (y ω, z ω))) = P.map w ⊗ₘ (κ ×ₖ Kernel.const W (P.map z)) := by
  have hPw : IsProbabilityMeasure (P.map w) := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  have hPz : IsProbabilityMeasure (P.map z) := (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun p : (W × E) × G => f (p.1.1, (p.1.2, p.2)) := hf.comp (by fun_prop)
  have hin : Measurable fun p : W × E => ∫⁻ c, f (p.1, (p.2, c)) ∂P.map z := hf'.lintegral_prod_right'
  rw [lintegral_map hf (hw.prodMk (hy.prodMk hz)), Measure.lintegral_compProd hf,
    ← lintegral_map (g := fun ω => ((w ω, y ω), z ω)) hf' ((hw.prodMk hy).prodMk hz), hi.map_prod_eq_prod_map_map (hw.prodMk hy).aemeasurable hz.aemeasurable,
    lintegral_prod _ hf'.aemeasurable, h, Measure.lintegral_compProd hin]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun q : E × G => f (x, q) := hf.comp measurable_prodMk_left
  rw [Kernel.prod_apply, Kernel.const_apply, lintegral_prod _ hx.aemeasurable]

end Phi44Eps.Proofs.LowerChainPath
