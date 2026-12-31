module

public import SigmaModel.Statements.Bg.Laws.ExteriorConditioning
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# ExteriorConditioning
Continuous exterior weights determine each integrable fibre pairing.
A countable dense subset of the common test graph gives one exceptional
null set (L224–L241, L4685–L4710).
-/

public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

private theorem ae_zero_of_continuous_weights {Ω 𝕜 : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [MetrizableSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [RCLike 𝕜]
    (ν : Measure Ω) {f : Ω → 𝕜} (hf : Integrable f ν)
    (h : ∀ w : C(Ω, ℝ), (∫ η, w η • f η ∂ν) = 0) : f =ᵐ[ν] 0 := by
  let : MetricSpace Ω := TopologicalSpace.metrizableSpaceMetric Ω
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs => ?_
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hp (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  let w (j : ℕ) : C(Ω, ℝ) :=
    ⟨fun η => (thickenedIndicator (hp j) s η : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hp j) s).continuous⟩
  have ht : Tendsto (fun j => ∫ η, w j η • f η ∂ν) atTop
      (𝓝 (∫ η, s.indicator f η ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun η => ‖f η‖)
    · exact Eventually.of_forall fun j =>
        (w j).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable
    · refine Eventually.of_forall fun j => ae_of_all _ fun η => ?_
      rw [norm_smul]
      change ‖(thickenedIndicator (hp j) s η : ℝ)‖ * ‖f η‖ ≤ ‖f η‖
      rw [Real.norm_of_nonneg NNReal.zero_le_coe]
      exact mul_le_of_le_one_left (norm_nonneg _) (thickenedIndicator_le_one (hp j) s η)
    · exact hf.norm
    · refine ae_of_all _ fun η => ?_
      have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hη := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hp hδ s) η
      have hr := (NNReal.continuous_coe.tendsto _).comp hη
      by_cases hmem : η ∈ s <;>
        simpa [w, Function.comp_def, hs.closure_eq, hmem, Set.indicator_apply] using
          hr.smul (tendsto_const_nhds (x := f η))
  rw [integral_indicator hs.measurableSet] at ht
  exact tendsto_nhds_unique ht (by simpa only [h] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : 𝕜)) atTop (𝓝 0)))

private theorem integrable_pairing {Y 𝕜 E : Type*} [MeasurableSpace Y] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {μ : Measure Y}
    {u v : Y → E} (hu : Integrable u μ) (hv : AEStronglyMeasurable v μ)
    {C : ℝ} (hb : ∀ y, ‖v y‖ ≤ C) :
    Integrable (fun y => ⟪u y, v y⟫_𝕜) μ := by
  refine (hu.norm.mul_const C).mono (hu.aestronglyMeasurable.inner hv) ?_
  refine ae_of_all _ fun y => (norm_inner_le_norm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)).trans (le_abs_self _)

private theorem continuous_pairing {X 𝕜 E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [SecondCountableTopology E] {μ : Measure X} {u : X → E}
    (hu : Integrable u μ) :
    Continuous (fun a : C(X, E) => ∫ x, ⟪u x, a x⟫_𝕜 ∂μ) := by
  have hi (a : C(X, E)) :=
    integrable_pairing (𝕜 := 𝕜) hu a.continuous.aestronglyMeasurable a.norm_coe_le_norm
  refine (LipschitzWith.of_dist_le_mul (K := (∫ x, ‖u x‖ ∂μ).toNNReal) ?_).continuous
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hi a) (hi b),
    Real.coe_toNNReal _ (integral_nonneg fun _ => norm_nonneg _)]
  simp only [← inner_sub_right]
  calc
    ‖∫ x, ⟪u x, a x - b x⟫_𝕜 ∂μ‖ ≤ ∫ x, ‖⟪u x, a x - b x⟫_𝕜‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖u x‖ * ‖a - b‖ ∂μ := by
      refine integral_mono ((hi (a - b)).norm) (hu.norm.mul_const _) fun x => ?_
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((a - b).norm_coe_le_norm x) (norm_nonneg _))
    _ = (∫ x, ‖u x‖ ∂μ) * ‖a - b‖ := integral_mul_const _ _

private theorem ae_memLp_two {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup E] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {κ : Kernel Ω X} [IsMarkovKernel κ] {u : Ω × X → E} (hu : MemLp u 2 (ν ⊗ₘ κ)) :
    ∀ᵐ η ∂ν, MemLp (fun x => u (η, x)) 2 (κ η) := by
  have hsq := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hm : ∀ᵐ η ∂ν, AEStronglyMeasurable (fun x => u (η, x)) (κ η) :=
    AEStronglyMeasurable.ae_of_compProd (f := fun η x => u (η, x)) hu.aestronglyMeasurable
  filter_upwards [hm,
    ((Measure.integrable_compProd_iff hsq.aestronglyMeasurable).mp hsq).1] with η hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

private theorem fibre_pairing_weight {Ω X 𝕜 E : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SecondCountableTopology E]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {κ : Kernel Ω X} [IsMarkovKernel κ]
    {u : Ω × X → E} (hu : Integrable u (ν ⊗ₘ κ)) (a : C(X, E)) :
    Integrable (fun η => ∫ x, ⟪u (η, x), a x⟫_𝕜 ∂κ η) ν ∧
      ∀ w : C(Ω, ℝ), (∫ p, w p.1 • ⟪u p, a p.2⟫_𝕜 ∂(ν ⊗ₘ κ)) =
        ∫ η, w η • (∫ x, ⟪u (η, x), a x⟫_𝕜 ∂κ η) ∂ν := by
  let f (p : Ω × X) := ⟪u p, a p.2⟫_𝕜
  have hf : Integrable f (ν ⊗ₘ κ) :=
    integrable_pairing hu (a.continuous.aestronglyMeasurable.comp_measurable measurable_snd)
      (fun p => a.norm_coe_le_norm p.2)
  refine ⟨?_, fun w => ?_⟩
  · have hnorm := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).2
    refine hnorm.mono hf.aestronglyMeasurable.integral_kernel_compProd ?_
    exact ae_of_all _ fun η => (norm_integral_le_integral_norm _).trans (le_abs_self _)
  · have hw := hf.bdd_smul ‖w‖
      (w.continuous.aestronglyMeasurable.comp_measurable measurable_fst)
      (ae_of_all _ fun p : Ω × X => w.norm_coe_le_norm p.1)
    calc
      _ = ∫ η, ∫ x, w η • f (η, x) ∂κ η ∂ν := Measure.integral_compProd hw
      _ = _ := by simp only [f, integral_smul]

theorem ExteriorConditioning.proof : ExteriorConditioning.Stmt := by
  intro Ω X 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ν _ κ _ U V W hU hV h
  have hUit := hU.integrable (by norm_num)
  have hVit := hV.integrable (by norm_num)
  have htest (a : C(X, E) × C(X, F)) (ha : a ∈ W) :
      ∀ᵐ η ∂ν, (∫ x, ⟪U (η, x), a.1 x⟫_𝕜 ∂κ η) = ∫ x, ⟪V (η, x), a.2 x⟫_𝕜 ∂κ η := by
    obtain ⟨hAi, hAw⟩ := fibre_pairing_weight (𝕜 := 𝕜) hUit a.1
    obtain ⟨hBi, hBw⟩ := fibre_pairing_weight (𝕜 := 𝕜) hVit a.2
    have hz := ae_zero_of_continuous_weights ν (hAi.sub hBi) fun w => by
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub]
      · rw [← hAw w, ← hBw w, h a ha w, sub_self]
      · exact hAi.bdd_smul ‖w‖ w.continuous.aestronglyMeasurable (ae_of_all _ w.norm_coe_le_norm)
      · exact hBi.bdd_smul ‖w‖ w.continuous.aestronglyMeasurable (ae_of_all _ w.norm_coe_le_norm)
    exact hz.mono fun _ hη => sub_eq_zero.mp hη
  obtain ⟨D, hDW, hDc, hD⟩ := (IsSeparable.of_separableSpace W).exists_countable_dense_subset
  have hcount := (ae_ball_iff hDc).mpr fun a ha => htest a (hDW ha)
  filter_upwards [ae_memLp_two hU, ae_memLp_two hV, hcount] with η hu hv hd
  refine ⟨hu, hv, fun a ha => ?_⟩
  have hc := isClosed_eq
    ((continuous_pairing (𝕜 := 𝕜) (hu.integrable (by norm_num))).comp continuous_fst)
    ((continuous_pairing (𝕜 := 𝕜) (hv.integrable (by norm_num))).comp continuous_snd)
  exact hc.closure_subset_iff.mpr hd (hD ha)

end SigmaModel.Bg


