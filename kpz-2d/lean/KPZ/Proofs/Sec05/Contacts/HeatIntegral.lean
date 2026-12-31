module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiating a local heat convolution

For source data supported in a compact set, the derivative of the convolution
can be taken under the integral at positive times. Compactness supplies the
integrable dominator locally in the parameter.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace KPZ.Contacts

/-- Differentiate a parameterized integral when the source set is compact and
the partial derivative is jointly continuous on an open parameter domain. -/
public theorem contact_hasFDerivAt_setIntegral
    {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space Y]
    [SecondCountableTopologyEither Y F] [SecondCountableTopologyEither Y (E →L[ℝ] F)]
    {μ : Measure Y} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {K : Set Y} (hK : IsCompact K)
    {f : E → Y → F} {f' : E → Y → E →L[ℝ] F}
    (hf : ContinuousOn f.uncurry (U ×ˢ K)) (hf' : ContinuousOn f'.uncurry (U ×ˢ K))
    (hd : ∀ x ∈ U, ∀ y ∈ K, HasFDerivAt (fun z => f z y) (f' x y) x)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ y in K, f z y ∂μ) (∫ y in K, f' x y ∂μ) x := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hc : closedBall x (ε / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith only [hε])).trans hb
  have hcpt := (isCompact_closedBall x (ε / 2)).prod hK
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn (hf'.mono (prod_mono hc Subset.rfl))
  have hfn (z : E) (hz : z ∈ U) : ContinuousOn (f z) K :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hz, hy⟩)
  have hfd : ContinuousOn (f' x) K :=
    hf'.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)
  have hnear : ball x (ε / 2) ∈ 𝓝 x := ball_mem_nhds _ (half_pos hε)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x (ε / 2))
    (bound := fun _ => M) hnear
  · filter_upwards [hU.mem_nhds hx] with z hz
    exact (hfn z hz).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  · exact (hfn x hx).integrableOn_compact hK
  · exact hfd.aestronglyMeasurable_of_isCompact hK hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy z hz
    exact hM (z, y) ⟨ball_subset_closedBall hz, hy⟩
  · exact integrableOn_const hK.measure_ne_top
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy z hz
    exact hd z (hc (ball_subset_closedBall hz)) y hy

/-- A jointly continuous integrand gives a continuous integral on an open parameter domain. -/
private theorem contact_continuousOn_setIntegral
    {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space Y]
    [SecondCountableTopologyEither Y F] {μ : Measure Y} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {K : Set Y} (hK : IsCompact K)
    {f : E → Y → F} (hf : ContinuousOn f.uncurry (U ×ˢ K)) :
    ContinuousOn (fun z => ∫ y in K, f z y ∂μ) U := by
  intro x hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hc : closedBall x (ε / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith only [hε])).trans hb
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x (ε / 2)).prod hK).exists_bound_of_continuousOn
    (hf.mono (prod_mono hc Subset.rfl))
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated (bound := fun _ => M)
  · filter_upwards [hU.mem_nhds hx] with z hz
    exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hz, hy⟩)).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  · filter_upwards [ball_mem_nhds x (half_pos hε)] with z hz
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hM (z, y) ⟨ball_subset_closedBall hz, hy⟩
  · exact integrableOn_const hK.measure_ne_top
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    have hh := hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz, hy⟩)
    exact hh.continuousAt (hU.mem_nhds hx)

/-- Twice differentiating the compact integral in its parameter variables. -/
private theorem contact_contDiffOn_setIntegral₂
    {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space Y]
    [SecondCountableTopologyEither Y F] [SecondCountableTopologyEither Y (E →L[ℝ] F)]
    [SecondCountableTopologyEither Y (E →L[ℝ] E →L[ℝ] F)]
    {μ : Measure Y} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {K : Set Y} (hK : IsCompact K)
    {f : E → Y → F} {f' : E → Y → E →L[ℝ] F} {f'' : E → Y → E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f.uncurry (U ×ˢ K)) (hf' : ContinuousOn f'.uncurry (U ×ˢ K))
    (hf'' : ContinuousOn f''.uncurry (U ×ˢ K))
    (hd : ∀ x ∈ U, ∀ y ∈ K, HasFDerivAt (fun z => f z y) (f' x y) x)
    (hd' : ∀ x ∈ U, ∀ y ∈ K, HasFDerivAt (fun z => f' z y) (f'' x y) x) :
    ContDiffOn ℝ 2 (fun z => ∫ y in K, f z y ∂μ) U := by
  have H (x : E) (hx : x ∈ U) := contact_hasFDerivAt_setIntegral hU hK hf hf' hd (μ := μ) hx
  have H' (x : E) (hx : x ∈ U) := contact_hasFDerivAt_setIntegral hU hK hf' hf'' hd' (μ := μ) hx
  change ContDiffOn ℝ (1 + 1) _ U
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).mpr
    ⟨by simp, _, ?_, fun _ hx => (H _ hx).hasFDerivWithinAt⟩
  change ContDiffOn ℝ (0 + 1) _ U
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).mpr
    ⟨by simp, _, ?_, fun _ hx => (H' _ hx).hasFDerivWithinAt⟩
  exact contDiffOn_zero.mpr (contact_continuousOn_setIntegral hU hK hf'')

/-- The compact integral of a smooth kernel against a continuous weight is
twice differentiable, and its first two derivatives commute with the integral. -/
public theorem contact_weightedKernel_derivatives
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [SecondCountableTopologyEither Y ℝ]
    [SecondCountableTopologyEither Y (E →L[ℝ] ℝ)]
    [SecondCountableTopologyEither Y (E →L[ℝ] E →L[ℝ] ℝ)]
    {μ : Measure Y} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {K : Set Y} (hK : IsCompact K)
    {f : E → Y → ℝ} (hf : ContDiffOn ℝ 2 f.uncurry (U ×ˢ univ))
    {g : Y → ℝ} (hg : ContinuousOn g K) :
    let S := fun x => ∫ y in K, f x y * g y ∂μ
    ContDiffOn ℝ 2 S U ∧ ∀ x ∈ U,
      fderiv ℝ S x = ∫ y in K, g y • fderiv ℝ (fun z => f z y) x ∂μ ∧
      ∀ v w : E, (fderiv ℝ (fderiv ℝ S) x) v w =
        ∫ y in K, g y * (fderiv ℝ (fderiv ℝ (fun z => f z y)) x) v w ∂μ := by
  let L : E →L[ℝ] E × Y := ContinuousLinearMap.inl ℝ E Y
  let T (A : (E × Y) →L[ℝ] ℝ) : E →L[ℝ] ℝ := A.comp L
  let Tₗ := (ContinuousLinearMap.compL ℝ E (E × Y) ℝ).flip L
  let F' (p : E × Y) := T (fderiv ℝ f.uncurry p)
  let F'' (p : E × Y) := (fderiv ℝ F' p).comp L
  have hO : IsOpen (U ×ˢ (univ : Set Y)) := hU.prod isOpen_univ
  have hF' : ContDiffOn ℝ 1 F' (U ×ˢ univ) :=
    Tₗ.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hO (by norm_num))
  have hF'' : ContinuousOn F'' (U ×ˢ univ) :=
    ((ContinuousLinearMap.compL ℝ E (E × Y) (E →L[ℝ] ℝ)).flip L).continuous.comp_continuousOn
      (hF'.continuousOn_fderiv_of_isOpen hO le_rfl)
  let D (x : E) (y : Y) := g y • F' (x, y)
  let A (x : E) (y : Y) := g y • F'' (x, y)
  let H (x : E) (y : Y) := f x y * g y
  have hg' : ContinuousOn (fun p : E × Y => g p.2) (U ×ˢ K) :=
    hg.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hc : ContinuousOn H.uncurry (U ×ˢ K) :=
    (hf.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))).mul hg'
  have hcD : ContinuousOn D.uncurry (U ×ˢ K) :=
    hg'.smul (hF'.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
  have hcA : ContinuousOn A.uncurry (U ×ˢ K) :=
    hg'.smul (hF''.mono (prod_mono Subset.rfl (subset_univ _)))
  have h₁ (x : E) (hx : x ∈ U) (y : Y) :
      HasFDerivAt (fun z => f z y) (F' (x, y)) x := by
    have hl : HasFDerivAt (fun z : E => (z, y)) L x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    exact ((hf.contDiffAt (hO.mem_nhds ⟨hx, mem_univ _⟩)).differentiableAt
      (by norm_num)).hasFDerivAt.comp x hl
  have h₂ (x : E) (hx : x ∈ U) (y : Y) :
      HasFDerivAt (fun z => F' (z, y)) (F'' (x, y)) x := by
    have hl : HasFDerivAt (fun z : E => (z, y)) L x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    exact ((hF'.contDiffAt (hO.mem_nhds ⟨hx, mem_univ _⟩)).differentiableAt
      (by norm_num)).hasFDerivAt.comp x hl
  have hd (x : E) (hx : x ∈ U) (y : Y) (_ : y ∈ K) : HasFDerivAt (fun z => H z y) (D x y) x := by
    exact (h₁ x hx y).mul_const (g y)
  have hda (x : E) (hx : x ∈ U) (y : Y) (_ : y ∈ K) : HasFDerivAt (fun z => D z y) (A x y) x :=
    (h₂ x hx y).const_smul (g y)
  refine ⟨contact_contDiffOn_setIntegral₂ hU hK hc hcD hcA hd hda, ?_⟩
  intro x hx
  have hI := contact_hasFDerivAt_setIntegral hU hK hc hcD hd (μ := μ) hx
  have hEq : (fun z => ∫ y in K, D z y ∂μ) =ᶠ[𝓝 x] fderiv ℝ (fun z => ∫ y in K, H z y ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact (contact_hasFDerivAt_setIntegral hU hK hc hcD hd (μ := μ) hz).fderiv.symm
  have hII := (contact_hasFDerivAt_setIntegral hU hK hcD hcA hda (μ := μ) hx).congr_of_eventuallyEq hEq.symm
  refine ⟨hI.fderiv.trans (integral_congr_ae (ae_of_all _ fun y => ?_)), ?_⟩
  · change g y • F' (x, y) = g y • fderiv ℝ (fun z => f z y) x
    rw [(h₁ x hx y).fderiv]
  · intro v w
    change (fderiv ℝ (fderiv ℝ (fun z => ∫ y in K, H z y ∂μ)) x) v w = _
    rw [hII.fderiv]
    have hcont : ContinuousOn (A x) K :=
      hcA.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)
    let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    have hI₂ : IntegrableOn (A x) K μ := hcont.integrableOn_compact hK
    rw [ContinuousLinearMap.integral_apply hI₂,
      ContinuousLinearMap.integral_apply (hI₂.apply_continuousLinearMap v)]
    apply integral_congr_ae
    filter_upwards with y
    have hE : (fun z => F' (z, y)) =ᶠ[𝓝 x] fderiv ℝ (fun z => f z y) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact (h₁ z hz y).fderiv.symm
    rw [← hE.fderiv_eq, (h₂ x hx y).fderiv]
    simp only [A, smul_apply, smul_eq_mul]

end KPZ.Contacts
