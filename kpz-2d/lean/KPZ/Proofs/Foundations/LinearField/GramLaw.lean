module

public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
The joint law of a family of white-noise tests depends only on its Gram matrix.
The passage from finite families to the full product follows from the equality of the laws
of all finite subfamilies.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

private theorem ae_eval_sum (hξ : IsWhiteNoise l ξ P) {ι : Type*}
    (S : Finset ι) (f : ι → NoiseSpace l) :
    ξ (∑ i ∈ S, f i) =ᵐ[P] fun ω => ∑ i ∈ S, ξ (f i) ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω h
    simp only [one_smul, add_zero, one_mul] at h
    linarith
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [hξ.ae_eval_smul_add 1 (f i) (∑ j ∈ S, f j), ih] with ω hadd hsum
    simpa only [one_smul, one_mul, hsum] using hadd

private theorem ae_eval_smul (hξ : IsWhiteNoise l ξ P) (a : ℝ) (u : NoiseSpace l) :
    ξ (a • u) =ᵐ[P] fun ω => a * ξ u ω := by
  filter_upwards [hξ.ae_eval_smul_add a u 0, ae_eval_sum hξ (∅ : Finset Unit) (fun _ => u)]
    with ω h hz
  simp only [Finset.sum_empty] at hz
  simpa only [add_zero, hz] using h

private theorem dual_map_eq [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    {ι : Type*} [Fintype ι] (u : ι → NoiseSpace l) (L : StrongDual ℝ (ι → ℝ))
    (c : ι → ℝ) (hc : ∀ v : ι → ℝ, L v = ∑ i, c i * v i) :
    (P.map (fun ω i => ξ (u i) ω)).map L =
      gaussianReal 0 (‖∑ i, c i • u i‖ ^ 2).toNNReal := by
  have hm : Measurable (fun ω i => ξ (u i) ω) := Measurable.of_eval fun i => Noise.measurable_eval hξ _
  rw [Measure.map_map L.continuous.measurable hm]
  have hae : L ∘ (fun ω i => ξ (u i) ω) =ᵐ[P] ξ (∑ i, c i • u i) := by
    filter_upwards [ae_eval_sum hξ Finset.univ (fun i => c i • u i),
      ae_all_iff.2 (fun i => ae_eval_smul hξ (c i) (u i))] with ω hω hsc
    rw [Function.comp_apply, hc, hω]
    exact Finset.sum_congr rfl fun i _ => (hsc i).symm
  rw [Measure.map_congr hae, (hξ.hasLaw_eval _).map_eq]

private theorem norm_sum_eq_of_gram {ι : Type*} [Fintype ι]
    (u v : ι → NoiseSpace l) (c : ι → ℝ)
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    ‖∑ i, c i • u i‖ ^ 2 = ‖∑ i, c i • v i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, h]

/-- Equality of Gram matrices identifies the laws on the full product. -/
public theorem map_tests_eq_of_gram [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    {ι : Type} (u v : ι → NoiseSpace l)
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    P.map (fun ω i => ξ (u i) ω) = P.map (fun ω i => ξ (v i) ω) := by
  classical
  apply map_eq_map_of_finite (fun i => Noise.measurable_eval hξ (u i))
    (fun i => Noise.measurable_eval hξ (v i))
  intro J
  apply Measure.ext_of_charFunDual
  funext L
  let c (i : J) := L (Pi.single i (1 : ℝ))
  have hc (z : J → ℝ) : L z = ∑ i, c i * z i := by
    have hz : z = ∑ i : J, z i • Pi.single i (1 : ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    dual_map_eq hξ (fun i : J => u i) L c hc, dual_map_eq hξ (fun i : J => v i) L c hc,
    norm_sum_eq_of_gram (fun i : J => u i) (fun i : J => v i) c (fun i j => h i j)]

end KPZ.Foundations.LinearField
