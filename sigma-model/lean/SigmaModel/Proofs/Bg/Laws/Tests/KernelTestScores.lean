module

public import SigmaModel.Statements.Bg.Laws.MeasurableTests

/-!
# `KernelTestScores.Stmt`

Regularity of the conditional variational scores at L4753, L5816–L5825 and L7503–L7512.
The finite fibre measure includes the unnormalized exterior weight of L5729.

-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel.Bg
namespace KernelTestScores

private def graphTerm {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace F] (j : C(X × E × F, ℝ)) (a : C(X, E) × C(X, F)) : C(X, ℝ) :=
  j.comp ((ContinuousMap.id X).prodMk (a.1.prodMk a.2))

private theorem measurableSet_integrableSections {Ω X E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel Ω X) [IsSFiniteKernel κ] {U : Ω × X → E} (hU : StronglyMeasurable U) :
    MeasurableSet {η | Integrable (fun x => U (η, x)) (κ η)} := by
  have heq : {η | Integrable (fun x => U (η, x)) (κ η)} =
      {η | (∫⁻ x, ‖U (η, x)‖ₑ ∂κ η) < ∞} := by
    ext η
    have hs : AEStronglyMeasurable (fun x => U (η, x)) (κ η) :=
      (hU.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    simp only [Set.mem_ofPred_eq, Integrable, hs, true_and, hasFiniteIntegral_iff_enorm]
  rw [heq]
  exact measurableSet_lt (hU.measurable.enorm.lintegral_kernel_prod_right' (κ := κ))
    measurable_const

private theorem stronglyMeasurable_pairing {S 𝕜 E : Type*}
    [MeasurableSpace S] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {U A : S → E} (hU : StronglyMeasurable U) (hA : StronglyMeasurable A) :
    StronglyMeasurable (fun x => RCLike.re ⟪U x, A x⟫_𝕜) :=
  (RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)).comp_stronglyMeasurable
    (hU.prodMk hA)

variable {Ω X 𝕜 E F : Type*} [MeasurableSpace Ω]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem measurable_score [SecondCountableTopology E] [SecondCountableTopology F]
    (κ : Kernel Ω X) [IsSFiniteKernel κ] {U : Ω × X → E} {V : Ω × X → F}
    (hU : StronglyMeasurable U) (hV : StronglyMeasurable V)
    (j : C(X × E × F, ℝ)) (a : C(X, E) × C(X, F)) :
    Measurable fun η => kernelTestScore (𝕜 := 𝕜) κ U V j η a := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have ha₁ := a.1.continuous.stronglyMeasurable.comp_measurable
    (measurable_snd : Measurable (Prod.snd : Ω × X → X))
  have ha₂ := a.2.continuous.stronglyMeasurable.comp_measurable
    (measurable_snd : Measurable (Prod.snd : Ω × X → X))
  have hj := (graphTerm j a).continuous.stronglyMeasurable.comp_measurable
    (measurable_snd : Measurable (Prod.snd : Ω × X → X))
  have hf := ((stronglyMeasurable_pairing (𝕜 := 𝕜) hU ha₁).add
    (stronglyMeasurable_pairing (𝕜 := 𝕜) hV ha₂)).add hj
  have hgood := (measurableSet_integrableSections κ hU).inter
    (measurableSet_integrableSections κ hV)
  classical
  exact (hf.integral_kernel_prod_right' (κ := κ)).measurable.ite hgood measurable_const

omit [MeasurableSpace X] [BorelSpace X] in
private theorem norm_pairing_le [CompactSpace X] (u : E) (a : C(X, E)) (x : X) :
    ‖RCLike.re ⟪u, a x⟫_𝕜‖ ≤ ‖u‖ * ‖a‖ :=
  (RCLike.norm_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm a x) (norm_nonneg u)))

private theorem integrable_pairing [CompactSpace X] [SecondCountableTopology E]
    {μ : Measure X} {U : X → E} (hU : Integrable U μ) (a : C(X, E)) :
    Integrable (fun x => RCLike.re ⟪U x, a x⟫_𝕜) μ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hcont : Continuous (fun p : E × E => RCLike.re ⟪p.1, p.2⟫_𝕜) :=
    RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)
  have hmeas := hcont.comp_aestronglyMeasurable
    (hU.aestronglyMeasurable.prodMk a.continuous.stronglyMeasurable.aestronglyMeasurable)
  exact (hU.norm.mul_const ‖a‖).mono' hmeas
    (Filter.Eventually.of_forall fun x => norm_pairing_le (𝕜 := 𝕜) (U x) a x)

private theorem continuous_integral_pairing [CompactSpace X] [SecondCountableTopology E]
    {μ : Measure X} {U : X → E} (hU : Integrable U μ) :
    Continuous fun a : C(X, E) => ∫ x, RCLike.re ⟪U x, a x⟫_𝕜 ∂μ := by
  let K : ℝ≥0 := ⟨∫ x, ‖U x‖ ∂μ, integral_nonneg fun x => norm_nonneg (U x)⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro a b
  have hsub :
      (∫ x, RCLike.re ⟪U x, a x⟫_𝕜 ∂μ) - (∫ x, RCLike.re ⟪U x, b x⟫_𝕜 ∂μ) =
        ∫ x, RCLike.re ⟪U x, (a - b) x⟫_𝕜 ∂μ := by
    rw [← integral_sub (integrable_pairing hU a) (integrable_pairing hU b)]
    simp only [ContinuousMap.sub_apply, inner_sub_right, map_sub]
  rw [dist_eq_norm, dist_eq_norm, hsub]
  calc
    _ ≤ ∫ x, ‖RCLike.re ⟪U x, (a - b) x⟫_𝕜‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖U x‖ * ‖a - b‖ ∂μ :=
      integral_mono_ae (integrable_pairing hU (a - b)).norm (hU.norm.mul_const _)
        (Filter.Eventually.of_forall fun x => norm_pairing_le (𝕜 := 𝕜) (U x) (a - b) x)
    _ = (K : ℝ) * ‖a - b‖ := integral_mul_const _ _

private theorem continuous_integral_graphTerm [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (j : C(X × E × F, ℝ)) :
    Continuous fun a : C(X, E) × C(X, F) => ∫ x, graphTerm j a x ∂μ := by
  have hgraph : Continuous (graphTerm j) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h₁ : Continuous fun p : (C(X, E) × C(X, F)) × X => p.1.1 p.2 :=
      ContinuousEval.continuous_eval.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h₂ : Continuous fun p : (C(X, E) × C(X, F)) × X => p.1.2 p.2 :=
      ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact j.continuous.comp (continuous_snd.prodMk (h₁.prodMk h₂))
  have hint : Continuous fun f : C(X, ℝ) => ∫ x, f x ∂μ := by
    refine (continuous_integral.comp (ContinuousMap.toLp 1 μ ℝ).continuous).congr ?_
    exact fun f => integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) μ f)
  exact hint.comp hgraph

private theorem continuous_score [CompactSpace X]
    [SecondCountableTopology E] [SecondCountableTopology F]
    (κ : Kernel Ω X) {U : Ω × X → E} {V : Ω × X → F}
    (j : C(X × E × F, ℝ)) (η : Ω) [IsFiniteMeasure (κ η)] :
    Continuous fun a => kernelTestScore (𝕜 := 𝕜) κ U V j η a := by
  by_cases h : Integrable (fun x => U (η, x)) (κ η) ∧ Integrable (fun x => V (η, x)) (κ η)
  · have h₁ := (continuous_integral_pairing (𝕜 := 𝕜) h.1).comp
      (continuous_fst : Continuous (Prod.fst : C(X, E) × C(X, F) → C(X, E)))
    have h₂ := (continuous_integral_pairing (𝕜 := 𝕜) h.2).comp
      (continuous_snd : Continuous (Prod.snd : C(X, E) × C(X, F) → C(X, F)))
    refine ((h₁.add h₂).add (continuous_integral_graphTerm (κ η) j)).congr fun a => ?_
    have hu := integrable_pairing (𝕜 := 𝕜) h.1 a.1
    have hv := integrable_pairing (𝕜 := 𝕜) h.2 a.2
    have hj : Integrable (graphTerm j a) (κ η) :=
      (graphTerm j a).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [kernelTestScore, ite_eq_left h]
    exact ((integral_add (hu.add hv) hj).trans
      (congrArg (· + ∫ x, graphTerm j a x ∂κ η) (integral_add hu hv))).symm
  · simp only [kernelTestScore, ite_eq_right h]
    exact continuous_const

end KernelTestScores

theorem KernelTestScores.proof : KernelTestScores.Stmt := by
  intro Ω X 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ κ _ U V j hfin hU hV
  refine ⟨KernelTestScores.measurable_score κ hU hV j, fun η => ?_⟩
  let := hfin η
  exact KernelTestScores.continuous_score κ j η

end SigmaModel.Bg
