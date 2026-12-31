module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products
public import SigmaModel.Proofs.Bg.Gauss.Jets.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrated relative derivatives for DensityTransferBound (L1507–L1514)

Apply the product rule at the base output and differentiate the dominated parameter integral.
-/

public section

namespace SigmaModel.DensityTransferBound

open MeasureTheory Bg

variable {E W Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing W] [NormedAlgebra ℝ W] [CompleteSpace W] [FiniteDimensional ℝ E]
  [MeasurableSpace Ω]

/-- A nonnegative majorant depending only on the tangent coordinates may be integrated
using either ambient realization of the same projected Gaussian. -/
theorem projected_majorant {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure Ω) (ν : Measure S) (P : Ω → T) (Q : S → T) (hP : Measurable P)
    (hQ : Measurable Q) (hLaw : μ.map P = ν.map Q) (H : T → ℝ)
    (hH : AEStronglyMeasurable H (ν.map Q))
    (hH₀ : ∀ x, 0 ≤ H x) (Φ : S → ℝ) (hΦ : Integrable Φ ν)
    (h : ∀ᵐ Z ∂ν, H (Q Z) ≤ Φ Z) :
    Integrable (fun v => H (P v)) μ ∧
      (∫ v, H (P v) ∂μ) ≤ ∫ Z, Φ Z ∂ν := by
  have hi : Integrable H (ν.map Q) := by
    rw [integrable_map_measure hH hQ.aemeasurable]
    refine hΦ.mono' (hH.comp_aemeasurable hQ.aemeasurable) ?_
    exact h.mono fun Z hZ => by
      simpa only [Function.comp_apply, Real.norm_of_nonneg (hH₀ _)] using hZ
  have hH' : AEStronglyMeasurable H (μ.map P) := hLaw.symm ▸ hH
  refine ⟨(integrable_map_measure hH' hP.aemeasurable).mp (hLaw.symm ▸ hi), ?_⟩
  calc
    _ = ∫ q, H q ∂μ.map P := (integral_map hP.aemeasurable hH').symm
    _ = ∫ Z, H (Q Z) ∂ν := by rw [hLaw, integral_map hQ.aemeasurable hH]
    _ ≤ _ := integral_mono_ae ((integrable_map_measure hH hQ.aemeasurable).mp hi) hΦ h

/-- Integrate a relative scalar weight bound using the constant-one bilinear jet estimate. -/
theorem integrate_relative_smul {E W Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ) {U : Set E} (hU : IsOpen U)
    (x : E) (hx : x ∈ U) (F : E → Ω → W) (p : E → Ω → ℝ)
    (M B : Ω → ℝ) (hM : Integrable M μ) (hB : Integrable B μ)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (fun q => p z q • F z q) μ)
    (hDom : ∀ᵐ q ∂μ, ContDiffOn ℝ r (fun z => p z q • F z q) U ∧
      ∀ z ∈ U, ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun z => p z q • F z q) z‖ ≤ M q)
    (hBase : ∀ᵐ q ∂μ, ContDiffAt ℝ r (p · q) x ∧ ContDiffAt ℝ r (F · q) x ∧
      jetNorm r (p · q) x * jetNorm r (F · q) x ≤ B q) :
    jetNorm r (fun z => ∫ q, p z q • F z q ∂μ) x ≤ ∫ q, B q ∂μ := by
  let H : E → Ω → W := fun z q => p z q • F z q
  have hmeas := IteratedFDerivMeasurable.proof μ r U H hU hm (hDom.mono fun _ h => h.1)
  obtain ⟨_, hI⟩ := ParametricIntegralJet.proof μ r U H M hU hM hmeas hDom
  obtain ⟨_, hInt, hbound⟩ := hI x hx
  refine hbound.trans (integral_mono_ae hInt hB ?_)
  filter_upwards [hBase] with q hq
  let L : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have h := JetNormBilinear.proof L r (p · q) (F · q) x hq.1 hq.2.1
  refine h.trans ((mul_le_of_le_one_left ?_ hL).trans hq.2.2)
  exact mul_nonneg (JetNormNonneg.proof r (p · q) x) (JetNormNonneg.proof r (F · q) x)

/-- Factorial jet norms of the lower orders are bounded by the whole jet. -/
theorem jetNorm_mono_order {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (r s : ℕ) (h : r ≤ s)
    (f : P → V) (x : P) : jetNorm r f x ≤ jetNorm s f x := by
  unfold jetNorm jetNormOver
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => by positivity)

/-- The jet norm at a parameter is measurable for every reference measure. -/
theorem jetNorm_aestronglyMeasurable {P V S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace S] (μ : Measure S) (r : ℕ) (F : P → S → V)
    {U : Set P} (hU : IsOpen U) {x : P} (hx : x ∈ U)
    (hF : ∀ t ∈ U, AEStronglyMeasurable (F t) μ)
    (hs : ∀ᵐ q ∂μ, ContDiffOn ℝ r (F · q) U) :
    AEStronglyMeasurable (fun q => jetNorm r (F · q) x) μ := by
  have h := IteratedFDerivMeasurable.proof μ r U F hU hF hs x hx
  unfold jetNorm jetNormOver
  exact Finset.aestronglyMeasurable_fun_sum _ fun k hk =>
    (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).norm.const_mul _

end SigmaModel.DensityTransferBound
