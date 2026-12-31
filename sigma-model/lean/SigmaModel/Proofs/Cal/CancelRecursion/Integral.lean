module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differentiating a bounded test against a smooth kernel
For `CalCancelRecursion`, P2:L4901–4903: the density is differentiated, the bounded test is not.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace SigmaModel.CalCancelRecursion

variable {E D Ω F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a bounded measurable function against a `C¹` kernel on a compact fibre is
`C¹` in the parameter. -/
theorem contDiffOn_one_integral_smul (μ : Measure Ω) [IsFiniteMeasure μ]
    {U : Set E} {W : Set D} {K : E × D → ℝ} (hU : IsOpen U) (hW : IsOpen W)
    (hK : ContDiffOn ℝ 1 K (U ×ˢ W)) {ι : Ω → D} (hι : Continuous ι) (hιW : ∀ ω, ι ω ∈ W)
    {G : Ω → F} (hG : AEStronglyMeasurable G μ) {C : ℝ} (hC : ∀ ω, ‖G ω‖ ≤ C) :
    ContDiffOn ℝ 1 (fun v => ∫ ω, K (v, ι ω) • G ω ∂μ) U := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hO : IsOpen (U ×ˢ W) := hU.prod hW
  let L : (E × D →L[ℝ] ℝ) → (E →L[ℝ] ℝ) := fun T => T.comp (ContinuousLinearMap.inl ℝ E D)
  have hL : Continuous L :=
    (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ E D)).continuous
  let d : E → Ω → E →L[ℝ] ℝ := fun v ω => L (fderiv ℝ K (v, ι ω))
  have hpair : Continuous fun p : E × Ω => (p.1, ι p.2) :=
    continuous_fst.prodMk (hι.comp continuous_snd)
  have hd : ContinuousOn (fun p : E × Ω => d p.1 p.2) (U ×ˢ univ) :=
    hL.comp_continuousOn ((hK.continuousOn_fderiv_of_isOpen hO le_rfl).comp
      hpair.continuousOn fun p hp => ⟨hp.1, hιW p.2⟩)
  have hKc : ContinuousOn (fun p : E × Ω => K (p.1, ι p.2)) (U ×ˢ univ) :=
    hK.continuousOn.comp hpair.continuousOn fun p hp => ⟨hp.1, hιW p.2⟩
  have hslice : ∀ v ∈ U, Continuous fun ω => K (v, ι ω) := fun v hv =>
    continuousOn_univ.mp (hKc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun ω _ => ⟨hv, mem_univ ω⟩)
  have hdslice : ∀ v ∈ U, Continuous fun ω => d v ω := fun v hv =>
    continuousOn_univ.mp (hd.comp (continuous_const.prodMk continuous_id).continuousOn
      fun ω _ => ⟨hv, mem_univ ω⟩)
  let S : (E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] F := ContinuousLinearMap.smulRightL ℝ E F
  let G' : E → Ω → E →L[ℝ] F := fun v ω => S (d v ω) (G ω)
  have hG'm : ∀ v ∈ U, AEStronglyMeasurable (G' v) μ := fun v hv =>
    S.aestronglyMeasurable_comp₂ (hdslice v hv).aestronglyMeasurable hG
  have key : ∀ x ∈ U, ∃ ε > 0, ∃ B : ℝ, Metric.closedBall x ε ⊆ U ∧
      (∀ v ∈ Metric.closedBall x ε, ∀ ω, ‖G' v ω‖ ≤ B) ∧
      (∀ v ∈ Metric.closedBall x ε, ∀ ω, ‖K (v, ι ω)‖ ≤ B) := by
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    have hc : IsCompact (Metric.closedBall x ε ×ˢ (univ : Set Ω)) :=
      (isCompact_closedBall x ε).prod isCompact_univ
    have hm : Metric.closedBall x ε ×ˢ (univ : Set Ω) ⊆ U ×ˢ univ :=
      Set.prod_mono hsub Subset.rfl
    obtain ⟨B₁, hB₁⟩ := hc.exists_bound_of_continuousOn (hd.mono hm)
    obtain ⟨B₂, hB₂⟩ := hc.exists_bound_of_continuousOn (hKc.mono hm)
    refine ⟨ε, hε, max (max B₁ 0 * max C 0) B₂, hsub, fun v hv ω => ?_, fun v hv ω => ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      change ‖ContinuousLinearMap.smulRight (d v ω) (G ω)‖ ≤ _
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul ((hB₁ (v, ω) ⟨hv, mem_univ ω⟩).trans (le_max_left _ _))
        ((hC ω).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · exact (hB₂ (v, ω) ⟨hv, mem_univ ω⟩).trans (le_max_right _ _)
  have hint : ∀ x ∈ U, Integrable (fun ω => K (x, ι ω) • G ω) μ := by
    intro x hx
    obtain ⟨ε, hε, B, _, _, hB⟩ := key x hx
    refine Integrable.of_bound ((hslice x hx).aestronglyMeasurable.smul hG)
      (B * max C 0) (ae_of_all _ fun ω => ?_)
    rw [norm_smul]
    exact mul_le_mul (hB x (Metric.mem_closedBall_self hε.le) ω)
      ((hC ω).trans (le_max_left _ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (hB x (Metric.mem_closedBall_self hε.le) ω))
  have hderiv : ∀ x ∈ U, HasFDerivAt (fun v => ∫ ω, K (v, ι ω) • G ω ∂μ)
      (∫ ω, G' x ω ∂μ) x := by
    intro x hx
    obtain ⟨ε, hε, B, hsub, hB, _⟩ := key x hx
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun v ω => K (v, ι ω) • G ω)
      (F' := G') (bound := fun _ => B) (Metric.closedBall_mem_nhds x hε) ?_ (hint x hx)
      (hG'm x hx) (ae_of_all _ fun ω v hv => hB v hv ω) (integrable_const B)
      (ae_of_all _ fun ω v hv => ?_)
    · filter_upwards [hU.mem_nhds hx] with v hv
      exact (hslice v hv).aestronglyMeasurable.smul hG
    · have hp : (v, ι ω) ∈ U ×ˢ W := ⟨hsub hv, hιW ω⟩
      have hKv : HasFDerivAt K (fderiv ℝ K (v, ι ω)) (v, ι ω) :=
        ((hK.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
      have hin : HasFDerivAt (fun y : E => (y, ι ω)) (ContinuousLinearMap.inl ℝ E D) v :=
        (hasFDerivAt_id v).prodMk (hasFDerivAt_const (ι ω) v)
      exact (hKv.comp v hin).smul_const (G ω)
  have hcont : ContinuousOn (fun x => ∫ ω, G' x ω ∂μ) U := by
    intro x hx
    obtain ⟨ε, hε, B, hsub, hB, _⟩ := key x hx
    refine (continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B)
      (ae_of_all _ fun ω => ?_)).continuousWithinAt
    · filter_upwards [hU.mem_nhds hx] with v hv
      exact hG'm v hv
    · filter_upwards [Metric.closedBall_mem_nhds x hε] with v hv
      exact ae_of_all _ fun ω => hB v hv ω
    · have h1 : ContinuousAt (fun v => d v ω) x :=
        (hd.continuousAt (x := (x, ω)) ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ ω⟩)).comp
          (f := fun v : E => (v, ω)) (continuousAt_id.prodMk continuousAt_const)
      exact ((S.flip (G ω)).continuous.continuousAt).comp h1
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr (hcont.congr fun x hx => (hderiv x hx).fderiv)

/-- The normalized average of a bounded measurable function is `C¹` in the parameter. -/
theorem contDiffOn_one_normalized_integral [CompleteSpace F] (μ : Measure Ω) [IsFiniteMeasure μ]
    {U : Set E} {W : Set D} {K : E × D → ℝ} (hU : IsOpen U) (hW : IsOpen W)
    (hK : ContDiffOn ℝ 1 K (U ×ˢ W)) {ι : Ω → D} (hι : Continuous ι) (hιW : ∀ ω, ι ω ∈ W)
    {G : Ω → F} (hG : AEStronglyMeasurable G μ) {C : ℝ} (hC : ∀ ω, ‖G ω‖ ≤ C)
    (hpos : ∀ v ∈ U, ∫ ω, K (v, ι ω) ∂μ ≠ 0) :
    ContDiffOn ℝ 1 (fun v => (∫ ω, K (v, ι ω) ∂μ)⁻¹ • ∫ ω, K (v, ι ω) • G ω ∂μ) U := by
  have h1 := contDiffOn_one_integral_smul (F := ℝ) μ hU hW hK hι hιW
    (G := fun _ => (1 : ℝ)) aestronglyMeasurable_const (C := 1) (fun _ => by simp)
  simp only [smul_eq_mul, mul_one] at h1
  exact (h1.inv hpos).smul (contDiffOn_one_integral_smul μ hU hW hK hι hιW hG hC)

end SigmaModel.CalCancelRecursion
