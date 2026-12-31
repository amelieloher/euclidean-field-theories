module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-!
# Differentiation of the normalized output law

L3338–L3343 and L3456. The numerator and the normalizer may have
different integrable bounds for their first derivatives.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory
open scoped Topology

private theorem integral_cOne {X V E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set V} (hU : IsOpen U) (μ : Measure X)
    (F : V → X → E) (B : X → ℝ) (hB : Integrable B μ)
    (hF : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hC : ∀ᵐ z ∂μ, ContDiffOn ℝ 1 (F · z) U ∧
      ∀ x ∈ U, ‖F x z‖ + ‖fderiv ℝ (F · z) x‖ ≤ B z) :
    ContDiffOn ℝ 1 (fun x => ∫ z, F x z ∂μ) U ∧
      ∀ x ∈ U, ∀ h : V, Integrable (fun z => fderiv ℝ (F · z) x h) μ ∧
        fderiv ℝ (fun x => ∫ z, F x z ∂μ) x h = ∫ z, fderiv ℝ (F · z) x h ∂μ := by
  have hs : ∀ᵐ z ∂μ, ContDiffOn ℝ (1 : ℕ) (F · z) U ∧
      ∀ x ∈ U, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (F · z) x‖ ≤ B z := by
    filter_upwards [hC] with z hz
    refine ⟨hz.1, fun x hx j hj => ?_⟩
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl
    · rw [norm_iteratedFDeriv_zero]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hz.2 x hx)
    · rw [norm_iteratedFDeriv_one]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hz.2 x hx)
  have hm := Bg.IteratedFDerivMeasurable.proof μ 1 U F hU hF (hs.mono fun _ hz => hz.1)
  obtain ⟨hc, hd⟩ := Bg.ParametricIntegralJet.proof μ 1 U F B hU hB hm hs
  refine ⟨hc, fun x hx h => ?_⟩
  obtain ⟨hi, he⟩ := (hd x hx).1 1 le_rfl
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => V) E (fun _ => h)
  refine ⟨?_, ?_⟩
  · simpa only [ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply]
      using ev.integrable_comp hi
  have he' := congrArg ev he
  rw [← ev.integral_comp_comm hi] at he'
  simpa only [ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply] using he'

/-- The quotient differentiates as two first moments against the same reference measure. -/
theorem normalized_integral_cOne {X V E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set V} (hU : IsOpen U) (μ : Measure X)
    (ρ : V → X → ℝ) (F : V → X → E) (B₀ B₁ : X → ℝ)
    (hb₀ : Integrable B₀ μ) (hb₁ : Integrable B₁ μ)
    (hρ : ∀ x ∈ U, AEStronglyMeasurable (ρ x) μ)
    (hF : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hC₀ : ∀ᵐ z ∂μ, ContDiffOn ℝ 1 (ρ · z) U ∧
      ∀ x ∈ U, ‖ρ x z‖ + ‖fderiv ℝ (ρ · z) x‖ ≤ B₀ z)
    (hC₁ : ∀ᵐ z ∂μ, ContDiffOn ℝ 1 (F · z) U ∧
      ∀ x ∈ U, ‖F x z‖ + ‖fderiv ℝ (F · z) x‖ ≤ B₁ z)
    (hpos : ∀ x ∈ U, 0 < ∫ z, ρ x z ∂μ) :
    let Z := fun x => ∫ z, ρ x z ∂μ
    let N := fun x => ∫ z, F x z ∂μ
    let Q := fun x => (Z x)⁻¹ • N x
    ContDiffOn ℝ 1 Q U ∧
      ∀ x ∈ U, ∀ h : V,
        Integrable (fun z => fderiv ℝ (ρ · z) x h) μ ∧
        Integrable (fun z => fderiv ℝ (F · z) x h) μ ∧ fderiv ℝ Q x h =
        (Z x)⁻¹ • ((∫ z, fderiv ℝ (F · z) x h ∂μ) -
          (∫ z, fderiv ℝ (ρ · z) x h ∂μ) • Q x) := by
  let Z := fun x => ∫ z, ρ x z ∂μ
  let N := fun x => ∫ z, F x z ∂μ
  let Q := fun x => (Z x)⁻¹ • N x
  change ContDiffOn ℝ 1 Q U ∧ _
  obtain ⟨hZ, dZ⟩ := integral_cOne hU μ ρ B₀ hb₀ hρ hC₀
  obtain ⟨hN, dN⟩ := integral_cOne hU μ F B₁ hb₁ hF hC₁
  have hQ : ContDiffOn ℝ 1 Q U :=
    (hZ.inv fun x hx => (hpos x hx).ne').smul hN
  refine ⟨hQ, fun x hx h => ⟨(dZ x hx h).1, (dN x hx h).1, ?_⟩⟩
  change fderiv ℝ Q x h =
    (Z x)⁻¹ • ((∫ z, fderiv ℝ (F · z) x h ∂μ) -
      (∫ z, fderiv ℝ (ρ · z) x h ∂μ) • Q x)
  have hnz : Z x ≠ 0 := (hpos x hx).ne'
  have hzx := ((hZ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hnx := ((hN.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hqx := ((hQ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hEq : (fun y => Z y • Q y) =ᶠ[𝓝 x] N := by
    filter_upwards [hU.mem_nhds hx] with y hy
    change Z y • ((Z y)⁻¹ • N y) = N y
    rw [smul_smul, mul_inv_cancel₀ (hpos y hy).ne', one_smul]
  have hp := (hzx.smul hqx).congr_of_eventuallyEq hEq.symm
  have he := congrArg (fun L : V →L[ℝ] E => L h) (hp.fderiv.symm.trans hnx.fderiv)
  change Z x • fderiv ℝ Q x h + fderiv ℝ Z x h • Q x = fderiv ℝ N x h at he
  rw [← (dN x hx h).2, ← (dZ x hx h).2, ← he, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ hnz, one_smul]

/-- A compact range gives uniform domination after a smooth outer readout. -/
theorem compact_readout_domination {X V Y E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set V} (hU : IsOpen U) {W K : Set Y} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) (μ : Measure X) [IsFiniteMeasure μ]
    (g : Y → E) (hg : ContDiffOn ℝ 1 g W) (a : V → X → Y) (B : X → ℝ)
    (hB : Integrable B μ) (ha : ∀ z, ContDiffOn ℝ 1 (a · z) U)
    (haK : ∀ x ∈ U, ∀ z, a x z ∈ K)
    (hd : ∀ x ∈ U, ∀ z, ‖fderiv ℝ (a · z) x‖ ≤ B z) :
    ∃ B' : X → ℝ, Integrable B' μ ∧
      ∀ z, ContDiffOn ℝ 1 (fun x => g (a x z)) U ∧
        ∀ x ∈ U, ‖g (a x z)‖ + ‖fderiv ℝ (fun y => g (a y z)) x‖ ≤ B' z := by
  have hcont : ContinuousOn (fun y => ‖g y‖ + ‖fderiv ℝ g y‖) K :=
    (hg.continuousOn.norm.add (hg.continuousOn_fderiv_of_isOpen hW le_rfl).norm).mono hKW
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have bound (y : Y) (hy : y ∈ K) : ‖g y‖ + ‖fderiv ℝ g y‖ ≤ C :=
    (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  refine ⟨fun z => C + C * B z, (integrable_const C).add (hB.const_mul C), fun z => ?_⟩
  refine ⟨hg.comp (ha z) (fun x hx => hKW (haK x hx z)), fun x hx => ?_⟩
  have hm := bound (a x z) (haK x hx z)
  have hda := ((ha z).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdg := (hg.contDiffAt (hW.mem_nhds (hKW (haK x hx z)))).differentiableAt (by simp)
  change ‖g (a x z)‖ + ‖fderiv ℝ (g ∘ (a · z)) x‖ ≤ C + C * B z
  rw [fderiv_comp x hdg hda]
  refine add_le_add ((le_add_of_nonneg_right (norm_nonneg _)).trans hm) ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((le_add_of_nonneg_left (norm_nonneg _)).trans hm) (hd x hx z)
      (norm_nonneg _) hC)

/-- A compact chart range and an integrable velocity envelope give a smooth prediction. -/
theorem compact_normalized_readout {X V Y E : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set V} (hU : IsOpen U) {W K : Set Y} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : Y → ℝ) (F : Y → E) (hρ : ContDiffOn ℝ 1 ρ W) (hF : ContDiffOn ℝ 1 F W)
    (hpos : ∀ y ∈ K, 0 < ρ y)
    (a : V → X → Y) (B : X → ℝ) (hB : Integrable B μ)
    (ha : ∀ z, ContDiffOn ℝ 1 (a · z) U)
    (hac : ∀ v ∈ U, Continuous (a v))
    (haK : ∀ v ∈ U, ∀ z, a v z ∈ K)
    (hd : ∀ v ∈ U, ∀ z, ‖fderiv ℝ (a · z) v‖ ≤ B z) :
    ContDiffOn ℝ 1 (fun v =>
      (∫ z, ρ (a v z) ∂μ)⁻¹ • ∫ z, F (a v z) ∂μ) U := by
  obtain ⟨B₀, hb₀, hc₀⟩ := compact_readout_domination hU hW hK hKW μ ρ hρ a B hB ha haK hd
  obtain ⟨B₁, hb₁, hc₁⟩ := compact_readout_domination hU hW hK hKW μ F hF a B hB ha haK hd
  have hm₀ (v : V) (hv : v ∈ U) : AEStronglyMeasurable (fun z => ρ (a v z)) μ := by
    apply Continuous.aestronglyMeasurable
    exact hρ.continuousOn.comp_continuous (hac v hv) (fun z => hKW (haK v hv z))
  have hm₁ (v : V) (hv : v ∈ U) : AEStronglyMeasurable (fun z => F (a v z)) μ := by
    apply Continuous.aestronglyMeasurable
    exact hF.continuousOn.comp_continuous (hac v hv) (fun z => hKW (haK v hv z))
  have hZ (v : V) (hv : v ∈ U) : 0 < ∫ z, ρ (a v z) ∂μ := by
    have hi : Integrable (fun z => ρ (a v z)) μ :=
      hb₀.mono' (hm₀ v hv) (ae_of_all _ fun z =>
        (le_add_of_nonneg_right (norm_nonneg _)).trans ((hc₀ z).2 v hv))
    rw [integral_pos_iff_support_of_nonneg (fun z => (hpos _ (haK v hv z)).le) hi]
    have hsup : Function.support (fun z => ρ (a v z)) = Set.univ :=
      Set.eq_univ_of_forall fun z => (hpos _ (haK v hv z)).ne'
    rw [hsup, measure_univ]
    exact zero_lt_one
  exact (normalized_integral_cOne hU μ (fun v z => ρ (a v z)) (fun v z => F (a v z)) B₀ B₁
    hb₀ hb₁ hm₀ hm₁ (ae_of_all _ hc₀) (ae_of_all _ hc₁) hZ).1

end SigmaModel.SpinContraction
