module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Squared wave norms under independent observation noise

The variance split applies to the product measures of the observation
chain in Proposition 8.22, paper lines 2614–2619.
-/

open MeasureTheory
open scoped ComplexConjugate

namespace Phi44.Proofs

/-- Adding an independent square-integrable centered noise adds its second moment. -/
public theorem exports_integral_norm_sq_add_prod {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : A → ℂ} {G : B → ℂ} (hF : MemLp F 2 μ) (hG : MemLp G 2 ν)
    (hmean : ∫ y, G y ∂ν = 0) :
    ∫ p : A × B, ‖F p.1 + G p.2‖ ^ 2 ∂(μ.prod ν) =
      (∫ x, ‖F x‖ ^ 2 ∂μ) + ∫ y, ‖G y‖ ^ 2 ∂ν := by
  let f (z : A × B) := ‖F z.1‖ ^ 2
  let g (z : A × B) := ‖G z.2‖ ^ 2
  let c (z : A × B) := F z.1 * conj (G z.2)
  have hf : Integrable f (μ.prod ν) :=
    (hF.comp_fst ν).integrable_norm_pow (p := 2) (by decide)
  have hg : Integrable g (μ.prod ν) :=
    (hG.comp_snd μ).integrable_norm_pow (p := 2) (by decide)
  have hGc : MemLp (fun y => conj (G y)) 2 ν :=
    hG.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hG.aestronglyMeasurable)
      (ae_of_all _ fun y => (Complex.norm_conj (G y)).symm)
  have hc : Integrable c (μ.prod ν) := (hF.comp_fst ν).integrable_mul (hGc.comp_snd μ)
  have hcr : Integrable (fun z => 2 * (c z).re) (μ.prod ν) :=
    (Complex.reCLM.integrable_comp hc).const_mul 2
  have hc₀ : ∫ z, c z ∂(μ.prod ν) = 0 := by
    unfold c
    rw [integral_prod_mul F (fun y => conj (G y))]
    change (∫ x, F x ∂μ) * (∫ y, Complex.conjCLE.toContinuousLinearMap (G y) ∂ν) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hG.integrable (by norm_num)), hmean, map_zero, mul_zero]
  have hnorm (z : A × B) : ‖F z.1 + G z.2‖ ^ 2 = f z + g z + 2 * (c z).re := by
    simpa only [f, g, c, Complex.sq_norm] using Complex.normSq_add (F z.1) (G z.2)
  have hcre : (∫ z, (c z).re ∂(μ.prod ν)) = 0 := by
    change (∫ z, Complex.reCLM (c z) ∂(μ.prod ν)) = 0
    have h := Complex.reCLM.integral_comp_comm hc
    change (∫ z, Complex.reCLM (c z) ∂(μ.prod ν)) = _ at h
    rw [h, hc₀, map_zero]
  simp_rw [hnorm]
  rw [integral_add (show Integrable (fun z => f z + g z) (μ.prod ν) from hf.add hg) hcr,
    integral_add hf hg, integral_const_mul, hcre, mul_zero, add_zero]
  unfold f g
  rw [integral_fun_fst (fun x => ‖F x‖ ^ 2), integral_fun_snd (fun y => ‖G y‖ ^ 2)]
  simp only [probReal_univ, one_smul]

end Phi44.Proofs
