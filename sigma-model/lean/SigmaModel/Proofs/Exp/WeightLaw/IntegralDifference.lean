module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products
public import SigmaModel.Proofs.Bg.Gauss.Jets.Basic

/-! # Difference of parameter integrals at a common test (L7087–L7092). -/

public section

namespace SigmaModel.WeightLaw

open MeasureTheory Bg Filter
open scoped Topology

variable {E W Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [MeasurableSpace Ω]

/-- A bounded test jet times the L¹ difference of two scalar density jets controls the
difference of their parameter integrals. The domination of the individual products justifies
differentiation and linearity of the integrals. -/
theorem integral_difference_jet (μ : Measure Ω) (r : ℕ) {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) (F : E → Ω → W) (p q : E → Ω → ℝ)
    (M : Ω → ℝ) (hM : Integrable M μ) {A : ℝ}
    (hF : ∀ᵐ v ∂μ, ContDiffAt ℝ r (F · v) x ∧
      jetNorm r (F · v) x ≤ A)
    (hpq : ∀ᵐ v ∂μ, ContDiffAt ℝ r (p · v) x ∧ ContDiffAt ℝ r (q · v) x)
    (hMeas : ∀ z ∈ U, AEStronglyMeasurable (fun v => p z v • F z v) μ ∧
      AEStronglyMeasurable (fun v => q z v • F z v) μ)
    (hDom : ∀ᵐ v ∂μ, ContDiffOn ℝ r (fun z => p z v • F z v) U ∧
      ContDiffOn ℝ r (fun z => q z v • F z v) U ∧
      ∀ z ∈ U, ∀ k ≤ r,
        ‖iteratedFDeriv ℝ k (fun z => p z v • F z v) z‖ ≤ M v ∧
        ‖iteratedFDeriv ℝ k (fun z => q z v • F z v) z‖ ≤ M v)
    (hL : Integrable (fun v => jetNorm r (fun z => p z v - q z v) x) μ) :
    ContDiffAt ℝ r
      (fun z => (∫ v, p z v • F z v ∂μ) - ∫ v, q z v • F z v ∂μ) x ∧
    jetNorm r (fun z => (∫ v, p z v • F z v ∂μ) - ∫ v, q z v • F z v ∂μ) x ≤
      A * ∫ v, jetNorm r (fun z => p z v - q z v) x ∂μ := by
  let H : E → Ω → W := fun z v => p z v • F z v - q z v • F z v
  have hm : ∀ z ∈ U, AEStronglyMeasurable (H z) μ :=
    fun z hz => (hMeas z hz).1.sub (hMeas z hz).2
  have hd : ∀ᵐ v ∂μ, ContDiffOn ℝ r (H · v) U ∧
      ∀ z ∈ U, ∀ k ≤ r, ‖iteratedFDeriv ℝ k (H · v) z‖ ≤ M v + M v := by
    filter_upwards [hDom] with v hv
    refine ⟨hv.1.sub hv.2.1, fun z hz k hk => ?_⟩
    have hk' : (k : WithTop ℕ∞) ≤ r := by exact_mod_cast hk
    change ‖iteratedFDeriv ℝ k ((fun z => p z v • F z v) -
      (fun z => q z v • F z v)) z‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((hv.1.contDiffAt (hU.mem_nhds hz)).of_le hk')
      ((hv.2.1.contDiffAt (hU.mem_nhds hz)).of_le hk')]
    exact (norm_sub_le _ _).trans (add_le_add (hv.2.2 z hz k hk).1 (hv.2.2 z hz k hk).2)
  have hii (z : E) (hz : z ∈ U) :
      Integrable (fun v => p z v • F z v) μ ∧ Integrable (fun v => q z v • F z v) μ := by
    constructor
    · apply hM.mono' (hMeas z hz).1
      filter_upwards [hDom] with v hv
      simpa using (hv.2.2 z hz 0 (Nat.zero_le r)).1
    · apply hM.mono' (hMeas z hz).2
      filter_upwards [hDom] with v hv
      simpa using (hv.2.2 z hz 0 (Nat.zero_le r)).2
  have heq : (fun z => ∫ v, H z v ∂μ) =ᶠ[𝓝 x]
      (fun z => (∫ v, p z v • F z v ∂μ) - ∫ v, q z v • F z v ∂μ) :=
    Filter.mem_of_superset (hU.mem_nhds hx) fun z hz =>
      integral_sub (hii z hz).1 (hii z hz).2
  have hm' := IteratedFDerivMeasurable.proof μ r U H hU hm (hd.mono fun _ h => h.1)
  obtain ⟨hs, hJ⟩ := ParametricIntegralJet.proof μ r U H (fun v => M v + M v)
    hU (hM.add hM) hm' hd
  obtain ⟨_, hInt, hBound⟩ := hJ x hx
  refine ⟨(hs.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq heq.symm, ?_⟩
  have heqJ : jetNorm r (fun z => ∫ v, H z v ∂μ) x =
      jetNorm r (fun z => (∫ v, p z v • F z v ∂μ) - ∫ v, q z v • F z v ∂μ) x := by
    unfold jetNorm jetNormOver
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  rw [← heqJ]
  refine hBound.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae hInt (hL.const_mul A)
  filter_upwards [hF, hpq] with v hv hp
  let L : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  have hL' : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have he : (H · v) = fun z => L (p z v - q z v) (F z v) := by
    funext z
    exact (sub_smul (p z v) (q z v) (F z v)).symm
  rw [he]
  have h := JetNormBilinear.proof L r (fun z => p z v - q z v) (F · v) x
    (hp.1.sub hp.2) hv.1
  refine h.trans ?_
  have h0 := JetNormNonneg.proof r (fun z => p z v - q z v) x
  have h1 := JetNormNonneg.proof r (F · v) x
  calc
    _ ≤ 1 * (jetNorm r (fun z => p z v - q z v) x * jetNorm r (F · v) x) :=
      mul_le_mul_of_nonneg_right hL' (mul_nonneg h0 h1)
    _ ≤ A * jetNorm r (fun z => p z v - q z v) x := by
      rw [one_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_left hv.2 h0

end SigmaModel.WeightLaw
