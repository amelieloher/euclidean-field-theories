module

public import Phi44Eps.Proofs.S1112.Bounds.SingleJump
import Phi44Eps.Proofs.S1112.Bounds.VertexDilation
import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the vertex equation before propagation

Paper lines 4482–4487. The unpropagated right hand side is the dilation
of a fixed signed measure. This formulation retains the exact constants
in the weighted estimates.
-/

open MeasureTheory Set Finset Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.Bounds

public theorem vertex_fourier_scale {m : ℕ} (μ : SignedMeasure (Fin m → Space)) (c r : ℝ) (q : Fin m → Space) :
    signedConfigFourier (c • μ.map (fun z i => r • z i)) q = c * signedConfigFourier μ (fun i => r • q i) := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have hf : Continuous (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
  have hm : Continuous (fun z : Fin m → Space => fun i => r • z i) := by fun_prop
  have hfi : Integrable (fun z => Real.cos (∑ i, ⟪q i, r • z i⟫)) μ.variation := .of_bound (hf.comp hm).aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  rw [signedConfigFourier, VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_map hm.measurable hf.aestronglyMeasurable hfi]
  simp only [signedConfigFourier, real_inner_smul_right, real_inner_smul_left, smul_eq_mul]

private theorem continuous_dilated_signedFourier {m : ℕ} (μ : SignedMeasure (Fin m → Space)) (q : Fin m → Space) :
    Continuous (fun t : ℝ => signedConfigFourier μ (fun i => t • q i)) := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have hc (t : ℝ) : Continuous (fun z : Fin m → Space => Real.cos (t * ∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_const.mul (continuous_config_phase q))
  have h : Continuous (fun t : ℝ => ∫ᵛ z, Real.cos (t * ∑ i, ⟪q i, z i⟫) ∂•μ) := VectorMeasure.continuous_of_dominated (bound := fun _ => 1) (fun t => (hc t).aestronglyMeasurable) (fun _ => .of_forall fun _ => Real.abs_cos_le_one _) (integrable_const 1) (.of_forall fun _ => by fun_prop)
  simpa only [signedConfigFourier, real_inner_smul_left, ← mul_sum] using h

private theorem continuous_dilated_configFourier {m : ℕ} (M : Measure (Fin m → Space)) [IsFiniteMeasure M] (q : Fin m → Space) :
    Continuous (fun t : ℝ => configFourier M (fun i => t • q i)) := by
  have h := continuous_dilated_signedFourier (signedDiff M 0) q
  simp only [signed_config_diff_fourier, configFourier, integral_zero_measure, sub_zero] at h
  exact h

public theorem vertex_coefficient_scale {ε r : ℝ} (hr : 0 < r) (hχ : 0 ≤ fixedScaledChi ε) (q : Space) :
    cutDensityFourier ε r q * measureFourier (fixedCutCov ε r) q = cutDensityFourier ε 1 (r • q) * measureFourier (fixedCutCov ε 1) (r • q) := by
  have hF : measureFourier (fixedCutCov ε r) q = r ^ alphaExp ε * measureFourier (fixedCutCov ε 1) (r • q) := by
    rw [fixedCutCov_scale ε hr hχ, measureFourier, integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]
    have hc : Continuous (fun x : Space => Real.cos ⟪q, x⟫) := by fun_prop
    rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
    simp only [measureFourier, real_inner_smul_right, real_inner_smul_left]
  have hQ : cutDensityFourier ε r q = r ^ (-alphaExp ε) * cutDensityFourier ε 1 (r • q) := by
    have hd : cutMass ε r = r ^ (-alphaExp ε) * cutMass ε 1 := by rw [cutMass, cutMass, Real.one_rpow]; ring
    rw [cutDensityFourier, cutDensityFourier, hd, norm_smul, Real.norm_of_nonneg hr.le]
    ring_nf
  rw [hF, hQ, mul_mul_mul_comm, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The positive part of the unpropagated right hand side, at the unit cutoff. -/
@[expose] public noncomputable def vertexJumpSum (N : Measure Space) (R S : Measure (Fin 4 → Space)) : Measure (Fin 4 → Space) :=
    (∑ i : Fin 4, displacePoint i N R) + S

public theorem jumpSum_finite (N : Measure Space) (R S : Measure (Fin 4 → Space)) [IsFiniteMeasure N] [IsFiniteMeasure R] [IsFiniteMeasure S] : IsFiniteMeasure (vertexJumpSum N R S) := by
  have h (i : Fin 4) : IsFiniteMeasure (displacePoint i N R) := by unfold displacePoint; infer_instance
  unfold vertexJumpSum
  infer_instance

private theorem jumpSum_fourier (N : Measure Space) (R S : Measure (Fin 4 → Space)) [IsFiniteMeasure N] [IsFiniteMeasure R] [IsFiniteMeasure S]
    (hN : IsEvenMeasure N) (q : Fin 4 → Space) (hq : ∑ i, q i = 0) : configFourier (vertexJumpSum N R S) q = (∑ i, measureFourier N (q i)) * configFourier R q + configFourier S q := by
  have h (i : Fin 4) : IsFiniteMeasure (displacePoint i N R) := by unfold displacePoint; infer_instance
  unfold vertexJumpSum
  rw [config_fourier_add, config_fourier_sum]
  simp_rw [displacePoint_fourier _ N R hN q hq, ← sum_mul]

public theorem vertex_integrated_fourier {ε : ℝ} {p : ℝ} (hp : 1 < p) (he : 0 ≤ ε) (he' : ε < 1)
    (hχ : 0 ≤ fixedScaledChi ε) [IsFiniteMeasure (fixedCutCov ε 1)] (hP : IsEvenMeasure (fixedCutCov ε 1))
    (hR : ∀ t > 0, vertexDefect ε t = t ^ p • (vertexDefect ε 1).map (fun z i => t • z i))
    (hS : ∀ t > 0, vertexForcing ε t = t ^ p • (vertexForcing ε 1).map (fun z i => t • z i))
    (hflow : ∀ t > 0, ∀ q : Fin 4 → Space, ∑ i, q i = 0 → HasDerivAt (fun t => signedConfigFourier (vertexDefect ε t) q)
      (t⁻¹ * ((∑ i, cutDensityFourier ε t (q i) * measureFourier (fixedCutCov ε t) (q i)) * signedConfigFourier (vertexDefect ε t) q + signedConfigFourier (vertexForcing ε t) q)) t) :
    let N := (cutDensityMeasure ε 1).conv (fixedCutCov ε 1)
    let P := vertexJumpSum N (vertexDefect ε 1).toJordanDecomposition.posPart (vertexForcing ε 1).toJordanDecomposition.posPart
    let Q := vertexJumpSum N (vertexDefect ε 1).toJordanDecomposition.negPart (vertexForcing ε 1).toJordanDecomposition.negPart
    ∀ q : Fin 4 → Space, ∑ i, q i = 0 → signedConfigFourier (vertexDefect ε 1) q = ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (configFourier P (fun i => t • q i) - configFourier Q (fun i => t • q i)) := by
  let N := (cutDensityMeasure ε 1).conv (fixedCutCov ε 1)
  let R := vertexDefect ε 1
  let S := vertexForcing ε 1
  let P := vertexJumpSum N R.toJordanDecomposition.posPart S.toJordanDecomposition.posPart
  let Q := vertexJumpSum N R.toJordanDecomposition.negPart S.toJordanDecomposition.negPart
  have hQfin : IsFiniteMeasure (cutDensityMeasure ε 1) := ⟨by rw [jump_cutDensity_mass he he' one_pos]; exact ENNReal.ofReal_lt_top⟩
  have hNfin : IsFiniteMeasure N := by unfold N Measure.conv; infer_instance
  have hN : IsEvenMeasure N := convolution_even (jump_cutDensity_even ε 1) hP
  have hPf := jumpSum_finite N R.toJordanDecomposition.posPart S.toJordanDecomposition.posPart
  have hQf := jumpSum_finite N R.toJordanDecomposition.negPart S.toJordanDecomposition.negPart
  change ∀ q : Fin 4 → Space, ∑ i, q i = 0 → signedConfigFourier R q = ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (configFourier P (fun i => t • q i) - configFourier Q (fun i => t • q i))
  intro q hq
  let F : ℝ → ℝ := fun t => signedConfigFourier (vertexDefect ε t) q
  let G : ℝ → ℝ := fun t => t ^ (p - 1) * (configFourier P (fun i => t • q i) - configFourier Q (fun i => t • q i))
  have hGc : Continuous G := ((continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p - 1))).mul ((continuous_dilated_configFourier P q).sub (continuous_dilated_configFourier Q q)))
  have heq (D : SignedMeasure (Fin 4 → Space)) (u : Fin 4 → Space) :
      configFourier D.toJordanDecomposition.posPart u - configFourier D.toJordanDecomposition.negPart u = signedConfigFourier D u := by
    rw [← signed_config_diff_fourier, signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
    change signedConfigFourier D.toJordanDecomposition.toSignedMeasure u = _
    rw [D.toSignedMeasure_toJordanDecomposition]
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (G t) t := by
    refine (hflow t ht q hq).congr_deriv ?_
    have hqt : ∑ i, t • q i = 0 := by rw [← smul_sum, hq, smul_zero]
    dsimp [G, P, Q]
    rw [jumpSum_fourier _ _ _ hN _ hqt, jumpSum_fourier _ _ _ hN _ hqt]
    simp_rw [N, convolution_cosine _ _ (jump_cutDensity_even ε 1), jump_cutDensity_fourier he he' one_pos, ← vertex_coefficient_scale ht hχ]
    rw [hR t ht, hS t ht, vertex_fourier_scale, vertex_fourier_scale, Real.rpow_sub_one ht.ne']
    change t⁻¹ * ((∑ i, cutDensityFourier ε t (q i) * measureFourier (fixedCutCov ε t) (q i)) * (t ^ p * signedConfigFourier R _) + t ^ p * signedConfigFourier S _) = _
    rw [← heq R, ← heq S]
    ring
  have hc : Continuous (fun t : ℝ => t ^ p * signedConfigFourier R (fun i => t • q i)) := (continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p))).mul (continuous_dilated_signedFourier R q)
  have hl : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hh := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow (by linarith : p ≠ 0), zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [show F t = t ^ p * signedConfigFourier R (fun i => t • q i) by dsimp only [F]; rw [hR t ht, vertex_fourier_scale]]
  have hr : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := (hd 1 one_pos).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0 : ℝ) < 1) (fun t ht => hd t ht.1) (hGc.intervalIntegrable _ _) hl hr
  rw [sub_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  exact h.symm

end Phi44Eps.Proofs.Bounds
