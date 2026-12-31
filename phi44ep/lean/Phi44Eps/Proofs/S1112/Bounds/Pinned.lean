module

public import Phi44Eps.Proofs.S1112.Bounds.FourierUnique
import Phi44Eps.Proofs.S1112.Bounds.Dilation
import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Phi44Eps.Proofs.S10.Calculus.Signed

/-!
# Pinned even signed measures

Paper lines 4286 and 4475. Projection modulo translations and symmetrization
preserve all the cosine transforms at frequencies with sum zero. Neither
operation increases the total variation.
-/

open MeasureTheory Set Finset Filter
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.Bounds

public noncomputable def pinEven {m : ℕ} [NeZero m] (μ : SignedMeasure (Fin m → Space)) : SignedMeasure (Fin m → Space) :=
    (1 / 2 : ℝ) • (μ.map pinConfig + (μ.map pinConfig).map (fun z => -z))

private theorem config_integrable_cos {m : ℕ} (μ : SignedMeasure (Fin m → Space)) (q : Fin m → Space) :
    Integrable (fun z => Real.cos (∑ i, ⟪q i, z i⟫)) μ.variation := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have hc : Continuous (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
  exact .of_bound hc.aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _)

public theorem pinEven_fourier {m : ℕ} [NeZero m] (μ : SignedMeasure (Fin m → Space)) (q : Fin m → Space) (hq : ∑ i, q i = 0) :
    signedConfigFourier (pinEven μ) q = signedConfigFourier μ q := by
  have hc : Continuous (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
  have hpin : Measurable (pinConfig : (Fin m → Space) → (Fin m → Space)) := by unfold pinConfig; fun_prop
  have h₁ : signedConfigFourier (μ.map pinConfig) q = signedConfigFourier μ q := by
    have hi : Integrable (fun z => Real.cos (∑ i, ⟪q i, pinConfig z i⟫)) μ.variation := by simpa only [config_phase_pin q _ hq] using config_integrable_cos μ q
    rw [signedConfigFourier, VectorMeasure.integral_map hpin hc.aestronglyMeasurable hi]
    simp_rw [config_phase_pin q _ hq]
    rfl
  have h₂ : signedConfigFourier ((μ.map pinConfig).map (fun z => -z)) q = signedConfigFourier (μ.map pinConfig) q := by
    have hi : Integrable (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, (-z) i⟫)) (μ.map pinConfig).variation := by
      simpa only [Pi.neg_apply, inner_neg_right, sum_neg_distrib, Real.cos_neg] using config_integrable_cos (μ.map pinConfig) q
    rw [signedConfigFourier, VectorMeasure.integral_map measurable_neg hc.aestronglyMeasurable hi]
    simp only [Pi.neg_apply, inner_neg_right, sum_neg_distrib, Real.cos_neg]
    rfl
  rw [pinEven, signedConfigFourier, VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_add_vectorMeasure (config_integrable_cos (μ.map pinConfig) q) (config_integrable_cos ((μ.map pinConfig).map (fun z => -z)) q)]
  change (1 / 2 : ℝ) * (signedConfigFourier (μ.map pinConfig) q + signedConfigFourier ((μ.map pinConfig).map (fun z => -z)) q) = _
  rw [h₂, h₁]
  ring

public theorem pinEven_even {m : ℕ} [NeZero m] (μ : SignedMeasure (Fin m → Space)) : (pinEven μ).map (fun z => -z) = pinEven μ := by
  have he (ν : SignedMeasure (Fin m → Space)) : (ν.map (fun z => -z)).map (fun z => -z) = ν := by
    apply VectorMeasure.ext
    intro s hs
    rw [VectorMeasure.map_apply _ measurable_neg hs, VectorMeasure.map_apply _ measurable_neg (measurable_neg hs)]
    congr 1
    ext z
    simp
  rw [pinEven, VectorMeasure.map_smul, VectorMeasure.map_add, he, add_comm]

public theorem pinEven_majorant {m : ℕ} [NeZero m] (μ : SignedMeasure (Fin m → Space)) :
    (pinEven μ).variation ≤ ENNReal.ofReal (1 / 2) • (μ.variation.map pinConfig + (μ.variation.map pinConfig).map (fun z => -z)) := by
  rw [pinEven, VectorMeasure.variation_smul, ← Measure.coe_nnreal_smul, ← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have hh := VectorMeasure.variation_add_le (μ := μ.map pinConfig) (ν := (μ.map pinConfig).map (fun z => -z))
  refine Measure.le_iff'.2 fun s => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' le_rfl ((hh.trans (add_le_add VectorMeasure.variation_map_le (VectorMeasure.variation_map_le.trans (Measure.map_mono VectorMeasure.variation_map_le measurable_neg)))) s)

public theorem pinEven_variation {m : ℕ} [NeZero m] (μ : SignedMeasure (Fin m → Space)) : (pinEven μ).variation univ ≤ μ.variation univ := by
  refine (pinEven_majorant μ univ).trans ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.add_apply _ _ univ, Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ,
    Measure.map_apply (by unfold pinConfig; fun_prop) MeasurableSet.univ, preimage_univ, ← two_mul, ← mul_assoc]
  have hh : ENNReal.ofReal (1 / 2) * 2 = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    norm_num
  rw [hh, one_mul]

public theorem pinEven_pinned {m : ℕ} [NeZero m] (μ : SignedMeasure (Fin m → Space)) : ∀ᵐ z ∂(pinEven μ).variation, z 0 = 0 := by
  have hp : MeasurableSet {z : Fin m → Space | z 0 = 0} := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hpin : Measurable (pinConfig : (Fin m → Space) → (Fin m → Space)) := by unfold pinConfig; fun_prop
  rw [ae_iff]
  apply le_antisymm _ bot_le
  refine (pinEven_majorant μ _).trans_eq ?_
  have hB : MeasurableSet {z : Fin m → Space | ¬ z 0 = 0} := hp.compl
  have hn : Measurable (fun z : Fin m → Space => -z) := measurable_neg
  rw [Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.map_apply hn hB,
    Measure.map_apply hpin (hn hB), Measure.map_apply hpin hB]
  have h1 : pinConfig ⁻¹' {z : Fin m → Space | ¬ z 0 = 0} = ∅ := by ext z; simp [pinConfig]
  have h2 : (pinConfig : (Fin m → Space) → (Fin m → Space)) ⁻¹' ((fun z => -z) ⁻¹' {z : Fin m → Space | ¬ z 0 = 0}) = ∅ := by ext z; simp [pinConfig]
  rw [h1, h2, measure_empty, add_zero, mul_zero, bot_eq_zero]

/-- The vertex defect is already pinned and even. -/
public theorem vertexDefect_even {ε r : ℝ} [IsFiniteMeasure (fixedCutCov ε r)] [IsFiniteMeasure (fixedCutShape ε 2 r)]
    (he : IsEvenMeasure (fixedCutCov ε r)) (hv : IsEvenMeasure (fixedCutShape ε 2 r)) : (vertexDefect ε r).map (fun z => -z) = vertexDefect ε r := by
  let P := fixedCutCov ε r
  let c := 6 * fixedCoupling ε * r ^ (-ε)
  have hStar : IsFiniteMeasure (fixedCutStar ε r) := by unfold fixedCutStar starConfig; infer_instance
  have hc : IsFiniteMeasure (ENNReal.ofReal c • fixedCutStar ε r) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have heStar : IsEvenMeasure (fixedCutStar ε r) := by
    have hpin : Measurable (pinConfig : (Fin 4 → Space) → (Fin 4 → Space)) := by unfold pinConfig; fun_prop
    unfold IsEvenMeasure fixedCutStar starConfig
    rw [Measure.map_map measurable_neg hpin]
    have heq : (fun z : Fin 4 → Space => -z) ∘ pinConfig = pinConfig ∘ (fun z : Fin 4 → Space => -z) := by funext z i; simp [pinConfig]; abel
    rw [heq, ← Measure.map_map hpin measurable_neg]
    change Measure.map pinConfig ((Measure.pi fun _ : Fin 4 => P).map (fun z i => -z i)) = _
    rw [Measure.pi_map_pi (fun i => (measurable_neg : Measurable fun x : Space => -x).aemeasurable)]
    simp only [show P.map (fun z => -z) = P from he, P]
  have hmap : (signedDiff (fixedCutShape ε 2 r) (ENNReal.ofReal c • fixedCutStar ε r)).map (fun z => -z) = signedDiff ((fixedCutShape ε 2 r).map (fun z => -z)) ((ENNReal.ofReal c • fixedCutStar ε r).map (fun z => -z)) := by
    simpa only [ENNReal.ofReal_one, one_smul] using (signedDiff_scale (fixedCutShape ε 2 r) (ENNReal.ofReal c • fixedCutStar ε r) _ measurable_neg (c := 1) zero_le_one).symm
  change (signedDiff (fixedCutShape ε 2 r) (ENNReal.ofReal c • fixedCutStar ε r)).map (fun z => -z) = _
  rw [hmap, show (fixedCutShape ε 2 r).map (fun z => -z) = fixedCutShape ε 2 r from hv, Measure.map_smul _ measurable_neg.aemeasurable, show (fixedCutStar ε r).map (fun z => -z) = fixedCutStar ε r from heStar]
  rfl

public theorem vertexDefect_pinned {ε r : ℝ} [IsFiniteMeasure (fixedCutCov ε r)] [IsFiniteMeasure (fixedCutShape ε 2 r)]
    (hp : ∀ᵐ z ∂fixedCutShape ε 2 r, z 0 = 0) : ∀ᵐ z ∂(vertexDefect ε r).variation, z 0 = 0 := by
  let c := 6 * fixedCoupling ε * r ^ (-ε)
  have hStar : IsFiniteMeasure (fixedCutStar ε r) := by unfold fixedCutStar starConfig; infer_instance
  have hc : IsFiniteMeasure (ENNReal.ofReal c • fixedCutStar ε r) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hvar : (vertexDefect ε r).variation ≤ fixedCutShape ε 2 r + ENNReal.ofReal c • fixedCutStar ε r := by
    change (signedDiff (fixedCutShape ε 2 r) (ENNReal.ofReal c • fixedCutStar ε r)).variation ≤ _
    rw [signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
    exact VectorMeasure.variation_sub_le.trans_eq (by rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure])
  have hpStar : ∀ᵐ z ∂fixedCutStar ε r, z 0 = 0 := by
    have hm : MeasurableSet {z : Fin 4 → Space | z 0 = 0} := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    rw [fixedCutStar, starConfig, ae_map_iff (by unfold pinConfig; fun_prop) hm]
    exact .of_forall fun _ => sub_self _
  exact ae_mono hvar (ae_add_measure_iff.mpr ⟨hp, Measure.ae_smul_measure hpStar _⟩)

end Phi44Eps.Proofs.Bounds
