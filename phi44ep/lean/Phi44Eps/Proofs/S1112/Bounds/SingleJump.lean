module

public import Phi44Eps.Proofs.S1112.Bounds.WeightedFlow
import Phi44Eps.Proofs.S1112.Bounds.VertexDilation
import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Phi44Eps.Proofs.S1112.Free.Heat
import Phi44Eps.Proofs.S1112.Free.Symbol
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-point displacement in the vertex equation

Paper lines 4484–4486. At unit cutoff the jump law is the convolution of
`Q₁` with `𝒫₁`. Its transform is the product in the vertex equation.
-/

open MeasureTheory Set Finset Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.Bounds

public theorem even_sine_zero {N : Measure Space} [IsFiniteMeasure N] (hN : IsEvenMeasure N) (q : Space) :
    ∫ x, Real.sin ⟪q, x⟫ ∂N = 0 := by
  have h := integral_map (μ := N) (φ := fun x : Space => -x) measurable_neg.aemeasurable (f := fun x => Real.sin ⟪q, x⟫) (by fun_prop)
  rw [show N.map (fun x => -x) = N from hN] at h
  simp only [inner_neg_right, Real.sin_neg, integral_neg] at h
  linarith

public theorem convolution_cosine (N P : Measure Space) [IsFiniteMeasure N] [IsFiniteMeasure P]
    (hN : IsEvenMeasure N) (q : Space) : measureFourier (N.conv P) q = measureFourier N q * measureFourier P q := by
  have hc (M : Measure Space) [IsFiniteMeasure M] : Integrable (fun x => Real.cos ⟪q, x⟫) M := .of_bound (by fun_prop) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have hs (M : Measure Space) [IsFiniteMeasure M] : Integrable (fun x => Real.sin ⟪q, x⟫) M := .of_bound (by fun_prop) 1 (.of_forall fun _ => Real.abs_sin_le_one _)
  rw [measureFourier, Measure.conv, integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable (fun x : Space => Real.cos ⟪q, x⟫) _)]
  simp_rw [inner_add_right, Real.cos_add]
  rw [integral_sub ((hc N).mul_prod (hc P)) ((hs N).mul_prod (hs P)), integral_prod_mul (fun x : Space => Real.cos ⟪q, x⟫) (fun x : Space => Real.cos ⟪q, x⟫), integral_prod_mul (fun x : Space => Real.sin ⟪q, x⟫) (fun x : Space => Real.sin ⟪q, x⟫), even_sine_zero hN, zero_mul, sub_zero]
  rfl

public theorem convolution_even {P Q : Measure Space} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : IsEvenMeasure P) (hQ : IsEvenMeasure Q) : IsEvenMeasure (P.conv Q) := by
  unfold IsEvenMeasure Measure.conv
  rw [Measure.map_map measurable_neg (by fun_prop)]
  have he : (fun x : Space => -x) ∘ (fun p : Space × Space => p.1 + p.2) =
      (fun p : Space × Space => p.1 + p.2) ∘ Prod.map Neg.neg Neg.neg := by funext p; simp [add_comm]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ measurable_neg measurable_neg,
    show P.map (fun x => -x) = P from hP, show Q.map (fun x => -x) = Q from hQ]

public theorem jump_cutDensity_mass {ε r : ℝ} (he : 0 ≤ ε) (he' : ε < 1) (hr : 0 < r) :
    cutDensityMeasure ε r univ = ENNReal.ofReal (alphaExp ε * cutMass ε r) := by
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hv := FreeField.cutMass_pos he' hr
  have hheat : Integrable (spaceHeatKernel r) := FreeField.integrable_heat (by positivity : 0 < r ^ 2)
  have hQ : Integrable (cutDensity ε r) := hheat.const_mul _
  have hQ0 : ∀ x, 0 ≤ cutDensity ε r x := fun x => mul_nonneg (mul_nonneg hα hv.le) (FreeField.heat_nonneg (sq_nonneg r) x)
  rw [cutDensityMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hQ (.of_forall hQ0)]
  simp only [cutDensity]
  rw [integral_const_mul, show ∫ x, spaceHeatKernel r x = 1 from FreeField.integral_heat_one (by positivity : 0 < r ^ 2), mul_one]

public theorem jump_cutDensity_even (ε r : ℝ) : IsEvenMeasure (cutDensityMeasure ε r) := by
  unfold IsEvenMeasure cutDensityMeasure
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS), withDensity_apply _ hS, ← lintegral_indicator (measurable_neg hS), ← lintegral_indicator hS,
    ← lintegral_neg_eq_self (S.indicator fun x => ENNReal.ofReal (cutDensity ε r x))]
  refine lintegral_congr fun x => ?_
  by_cases hx : -x ∈ S
  · rw [indicator_of_mem (show x ∈ (fun x => -x) ⁻¹' S from hx), indicator_of_mem hx]
    simp [cutDensity, spaceHeatKernel]
  · rw [indicator_of_notMem (show x ∉ (fun x => -x) ⁻¹' S from hx), indicator_of_notMem hx]

public theorem jump_cutDensity_fourier {ε r : ℝ} (he : 0 ≤ ε) (he' : ε < 1) (hr : 0 < r) (q : Space) :
    measureFourier (cutDensityMeasure ε r) q = cutDensityFourier ε r q := by
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hv := FreeField.cutMass_pos he' hr
  have hQ0 : ∀ x, 0 ≤ cutDensity ε r x := fun x => mul_nonneg (mul_nonneg hα hv.le) (FreeField.heat_nonneg (sq_nonneg r) x)
  have hme : Measurable (fun x : Space => ENNReal.ofReal (cutDensity ε r x)) := by unfold cutDensity spaceHeatKernel; fun_prop
  rw [measureFourier, cutDensityMeasure, integral_withDensity_eq_integral_toReal_smul hme (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hQ0 _), smul_eq_mul, cutDensity, mul_assoc (alphaExp ε * cutMass ε r)]
  rw [integral_const_mul, show (∫ x, spaceHeatKernel r x * Real.cos ⟪q, x⟫) = Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) from FreeField.integral_heat_cos (by positivity : 0 < r ^ 2) q]
  rfl

public theorem displacePoint_fourier {m : ℕ} [NeZero m] (i : Fin m) (N : Measure Space) [IsFiniteMeasure N]
    (M : Measure (Fin m → Space)) [IsFiniteMeasure M] (hN : IsEvenMeasure N) (q : Fin m → Space) (hq : ∑ j, q j = 0) :
    configFourier (displacePoint i N M) q = measureFourier N (q i) * configFourier M q := by
  let phase : (Fin m → Space) → ℝ := fun z => ∑ j, ⟪q j, z j⟫
  have hci : Integrable (fun z => Real.cos (phase z)) M := .of_bound ((Real.continuous_cos.comp (continuous_config_phase q)).aestronglyMeasurable) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have hsi : Integrable (fun z => Real.sin (phase z)) M := .of_bound ((Real.continuous_sin.comp (continuous_config_phase q)).aestronglyMeasurable) 1 (.of_forall fun _ => Real.abs_sin_le_one _)
  have hcn : Integrable (fun x => Real.cos ⟪q i, x⟫) N := .of_bound (by fun_prop) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have hsn : Integrable (fun x => Real.sin ⟪q i, x⟫) N := .of_bound (by fun_prop) 1 (.of_forall fun _ => Real.abs_sin_le_one _)
  have hm : Measurable (fun p : (Fin m → Space) × Space => pinConfig (p.1 + Pi.single i p.2)) := by
    unfold pinConfig
    refine Measurable.of_eval fun j => ?_
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hj : j = i <;> by_cases h0 : (0 : Fin m) = i <;> simp only [hj, h0, ite_true, ite_false] <;> fun_prop
  have hc : Continuous (fun z : Fin m → Space => Real.cos (∑ j, ⟪q j, z j⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
  rw [configFourier, displacePoint, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  have hh (p : (Fin m → Space) × Space) : (∑ j, ⟪q j, pinConfig (p.1 + Pi.single i p.2) j⟫) = phase p.1 + ⟪q i, p.2⟫ := by
    rw [config_phase_pin q _ hq]
    simp only [Pi.add_apply, inner_add_right, sum_add_distrib, phase]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same]
  simp_rw [hh, Real.cos_add]
  rw [integral_sub (hci.mul_prod hcn) (hsi.mul_prod hsn), integral_prod_mul (fun z => Real.cos (phase z)) (fun x : Space => Real.cos ⟪q i, x⟫), integral_prod_mul (fun z => Real.sin (phase z)) (fun x : Space => Real.sin ⟪q i, x⟫), even_sine_zero hN, mul_zero, sub_zero, mul_comm]
  rfl

end Phi44Eps.Proofs.Bounds
