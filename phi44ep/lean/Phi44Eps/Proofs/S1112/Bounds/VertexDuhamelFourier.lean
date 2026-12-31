module

public import Phi44Eps.Proofs.S1112.Bounds.Displacement
import Phi44Eps.Proofs.S1112.Bounds.SpreadKernel
import Phi44Eps.Proofs.S1112.Bounds.VertexDilation
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The finite-interval Duhamel formula for the vertex transforms

Paper lines 4473–4476. Integrate the scalar equation at fixed frequencies and
identify the integrating factor with the transform of the spread law.
-/

open MeasureTheory Set Finset Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.Bounds

private theorem scalar_interval {A F T : ℝ → ℝ} {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hA : ContinuousOn A (Ioi 0)) (hT : ContinuousOn T (Ioi 0))
    (hd : ∀ t > 0, HasDerivAt F (t⁻¹ * (A t * F t + T t)) t) :
    let E : ℝ → ℝ := fun t => Real.exp (∫ u in t..r, A u / u)
    F r = E s * F s + ∫ t in Ioo s r, E t * T t / t := by
  let a : ℝ → ℝ := fun t => A t / t
  let E : ℝ → ℝ := fun t => Real.exp (∫ u in t..r, a u)
  have hr := hs.trans hsr
  have ha : ContinuousOn a (Ioi 0) := hA.div continuous_id.continuousOn (fun _ hx => hx.ne')
  have hi (t : ℝ) (ht : 0 < t) : IntervalIntegrable a volume t r :=
    (ha.mono (fun x hx => (lt_min ht hr).trans_le hx.1)).intervalIntegrable
  have hE (t : ℝ) (ht : 0 < t) : HasDerivAt E (E t * -a t) t := by
    exact (intervalIntegral.integral_hasDerivAt_left (hi t ht) (ha.stronglyMeasurableAtFilter isOpen_Ioi t ht) (ha.continuousAt (Ioi_mem_nhds ht))).exp
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => E t * F t) (E t * T t / t) t := by
    refine ((hE t ht).mul (hd t ht)).congr_deriv ?_
    dsimp [a]; ring
  have hEc : ContinuousOn E (Ioi 0) := fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t => E t * T t / t) (Ioi 0) := (hEc.mul hT).div continuous_id.continuousOn (fun _ hx => hx.ne')
  have hii : IntervalIntegrable (fun t => E t * T t / t) volume s r := (hc.mono (fun x hx => (lt_min hs hr).trans_le hx.1)).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hder t ((lt_min hs hr).trans_le ht.1)) hii
  have hEr : E r = 1 := by simp [E]
  rw [hEr, one_mul, intervalIntegral.integral_of_le hsr.le, integral_Ioc_eq_integral_Ioo] at hFTC
  change F r = E s * F s + ∫ t in Ioo s r, E t * T t / t
  linarith only [hFTC]

private theorem config_fourier_dilate {m : ℕ} (μ : SignedMeasure (Fin m → Space)) (c r : ℝ) (q : Fin m → Space) :
    signedConfigFourier (c • μ.map (fun z i => r • z i)) q = c * ∫ᵛ z, Real.cos (r * ∑ i, ⟪q i, z i⟫) ∂•μ := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have hf : Continuous (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
  have hm : Continuous (fun z : Fin m → Space => fun i => r • z i) := by fun_prop
  have hfi : Integrable (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, r • z i⟫)) μ.variation :=
    .of_bound (hf.comp hm).aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  rw [signedConfigFourier, VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_map hm.measurable hf.aestronglyMeasurable hfi]
  simp only [real_inner_smul_right, ← mul_sum, smul_eq_mul]

private theorem continuous_config_fourier_dilate {m : ℕ} (μ : SignedMeasure (Fin m → Space)) (q : Fin m → Space) :
    Continuous (fun t : ℝ => ∫ᵛ z, Real.cos (t * ∑ i, ⟪q i, z i⟫) ∂•μ) := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have hc (t : ℝ) : Continuous (fun z : Fin m → Space => Real.cos (t * ∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_const.mul (continuous_config_phase q))
  exact VectorMeasure.continuous_of_dominated (bound := fun _ => 1) (fun t => (hc t).aestronglyMeasurable) (fun _ => .of_forall fun _ => Real.abs_cos_le_one _) (integrable_const 1) (.of_forall fun _ => by fun_prop)

/-- The Duhamel formula at each zero-sum frequency, before assembling the signed measures. -/
public theorem vertex_duhamel_fourier {ε : ℝ} {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (q : Fin 4 → Space) (hq : ∑ i, q i = 0)
    (hPc : ∀ i : Fin 4, ContinuousOn (fun t => measureFourier (fixedCutCov ε t) (q i)) (Ioi 0))
    (hS : ∀ t > 0, vertexForcing ε t = t ^ (4 * alphaExp ε - ε) • (vertexForcing ε 1).map (fun z i => t • z i))
    (hD : ∀ t > 0, HasDerivAt (fun t => signedConfigFourier (vertexDefect ε t) q)
      (t⁻¹ * ((∑ i, cutDensityFourier ε t (q i) * measureFourier (fixedCutCov ε t) (q i)) * signedConfigFourier (vertexDefect ε t) q + signedConfigFourier (vertexForcing ε t) q)) t)
    (hspread : ∀ t ∈ Ioo (0 : ℝ) r, ∀ x : Space,
      IntervalIntegrable (fun u => cutDensityFourier ε u x * measureFourier (fixedCutCov ε u) x / u) volume t r ∧
      measureFourier (spreadLaw ε t r) x = Real.exp (∫ u in t..r, cutDensityFourier ε u x * measureFourier (fixedCutCov ε u) x / u))
    (hfin : ∀ t ∈ Ioo (0 : ℝ) r, IsFiniteMeasure (spreadLaw ε t r)) (heven : ∀ t ∈ Ioo (0 : ℝ) r, IsEvenMeasure (spreadLaw ε t r)) :
    signedConfigFourier (vertexDefect ε r) q = signedConfigFourier (displaceAll (spreadLaw ε s r) (vertexDefect ε s)) q +
      ∫ t in Ioo s r, signedConfigFourier (displaceAll (spreadLaw ε t r) (vertexForcing ε t)) q / t := by
  let A : ℝ → ℝ := fun t => ∑ i, cutDensityFourier ε t (q i) * measureFourier (fixedCutCov ε t) (q i)
  let T : ℝ → ℝ := fun t => signedConfigFourier (vertexForcing ε t) q
  let F : ℝ → ℝ := fun t => signedConfigFourier (vertexDefect ε t) q
  let E : ℝ → ℝ := fun t => Real.exp (∫ u in t..r, A u / u)
  have hQ (i : Fin 4) : ContinuousOn (fun t => cutDensityFourier ε t (q i)) (Ioi 0) := by
    have hc : ContinuousOn (fun t : ℝ => t ^ (-alphaExp ε)) (Ioi 0) := fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl ht.ne')).continuousWithinAt
    unfold cutDensityFourier cutMass
    have hexp : Continuous (fun t : ℝ => Real.exp (-(t ^ 2 * ‖q i‖ ^ 2))) := by fun_prop
    exact (continuousOn_const.mul (hc.div_const _)).mul hexp.continuousOn
  have hAc : ContinuousOn A (Ioi 0) := continuousOn_finsetSum _ (fun i _ => (hQ i).mul (hPc i))
  have hTc : ContinuousOn T (Ioi 0) := by
    have hrp : ContinuousOn (fun t : ℝ => t ^ (4 * alphaExp ε - ε)) (Ioi 0) := fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl ht.ne')).continuousWithinAt
    refine (hrp.mul (continuous_config_fourier_dilate (vertexForcing ε 1) q).continuousOn).congr (fun t ht => ?_)
    dsimp [T]
    rw [hS t ht, config_fourier_dilate]
  have hE (t : ℝ) (ht : t ∈ Ioo 0 r) : E t = ∏ i, measureFourier (spreadLaw ε t r) (q i) := by
    unfold E A
    simp_rw [div_eq_mul_inv, sum_mul]
    rw [intervalIntegral.integral_finsetSum (fun i _ => by simpa only [div_eq_mul_inv] using (hspread t ht (q i)).1), Real.exp_sum]
    exact prod_congr rfl fun i _ => by simpa only [div_eq_mul_inv] using (hspread t ht (q i)).2.symm
  have he (t : ℝ) (ht : t ∈ Ioo 0 r) (μ : SignedMeasure (Fin 4 → Space)) :
      E t * signedConfigFourier μ q = signedConfigFourier (displaceAll (spreadLaw ε t r) μ) q := by
    have := hfin t ht
    rw [hE t ht, displaceAll_fourier _ _ (heven t ht) q hq]
  have hmain := scalar_interval hs hsr hAc hTc hD
  change F r = E s * F s + ∫ t in Ioo s r, E t * T t / t at hmain
  rw [show E s * F s = signedConfigFourier (displaceAll (spreadLaw ε s r) (vertexDefect ε s)) q from he s ⟨hs, hsr⟩ _] at hmain
  convert hmain using 2
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [← he t ⟨hs.trans ht.1, ht.2⟩ (vertexForcing ε t)]

end Phi44Eps.Proofs.Bounds
