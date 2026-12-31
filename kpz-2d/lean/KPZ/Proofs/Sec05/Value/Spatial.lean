module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Foundations.Flow.Existence.Jets
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Weak.Drift
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec05.Value.Cell
import Mathlib.Analysis.Calculus.ParametricIntegral
import KPZ.Proofs.Common.Cell

/-!
# Spatial averaging under a stationary law

The cancellation of the expected Laplacian in the proof of Corollary 5.3
follows from translation invariance and integration over a periodic cell.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Topology Laplacian ContDiff

namespace KPZ.ValueProof

open Foundations

private noncomputable def planarBasis := EuclideanSpace.basisFun (Fin 2) ℝ

private theorem directional_cell_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {g : Plane → ℝ} (hg : ContDiff ℝ 1 g) (hp : IsPeriodic l g) (e : Plane) :
    ∫ x in cell l, fderiv ℝ g x e = 0 := by
  let ρ := (volume : Measure Plane).restrict (cell l)
  let K := closedBall (0 : Plane) (l.toReal + ‖e‖)
  let G (t : ℝ) (x : Plane) := g (x + t • e)
  let D (t : ℝ) (x : Plane) := fderiv ℝ g (x + t • e) e
  have hD : Continuous (fun x => fderiv ℝ g x e) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hg.continuous_fderiv (by norm_num))
  obtain ⟨y, _, hy⟩ := (show IsCompact K from isCompact_closedBall _ _).exists_isMaxOn
    ⟨0, mem_closedBall_self (by positivity)⟩ hD.norm.continuousOn
  have hderiv (x : Plane) (t : ℝ) : HasDerivAt (G · x) (D t x) t := by
    have hu : HasDerivAt (fun r : ℝ => x + r • e) e t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const e).const_add x
    exact ((hg.differentiable one_ne_zero (x + t • e)).hasFDerivAt.comp_hasDerivAt t hu)
  have hG (t : ℝ) : Continuous (G t) := hg.continuous.comp (continuous_id.add continuous_const)
  have hInt : Integrable (G 0) ρ :=
    ((hG 0).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) l.toReal)).mono_set
      (KPZ.cell_subset_ball hl hlt)
  have hbound : ∀ᵐ x ∂ρ, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖D t x‖ ≤ ‖fderiv ℝ g y e‖ := by
    filter_upwards [ae_restrict_mem (Maps.measurableSet_cell l)] with x hx t ht
    apply hy
    rw [mem_closedBall_zero_iff]
    have hx' := mem_closedBall_zero_iff.mp (KPZ.cell_subset_ball hl hlt hx)
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    exact (norm_add_le _ _).trans (add_le_add hx' (by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht'))
  have hvol : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt (isCompact_closedBall _
      _).measure_lt_top
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := D)
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (hG t).aestronglyMeasurable) hInt
    (by simpa only [D, zero_smul, add_zero] using hD.aestronglyMeasurable (μ := ρ))
    hbound (integrable_const _) (Eventually.of_forall fun x t _ => hderiv x t)).2
  have hc : (fun t => ∫ x, G t x ∂ρ) = fun _ : ℝ => ∫ x, g x ∂ρ :=
    funext fun t => integral_cell_translate hl hlt hp (t • e)
  rw [hc] at hd
  simpa only [D, zero_smul, add_zero] using hd.unique (hasDerivAt_const 0 (∫ x, g x ∂ρ))

private theorem laplacian_cell_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (hp : IsPeriodic l f) :
    ∫ x in cell l, Δ f x = 0 := by
  let e := planarBasis
  let D (i : Fin 2) (x : Plane) := fderiv ℝ f x (e i)
  have hD (i : Fin 2) : ContDiff ℝ 1 (D i) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hf.fderiv_right (by norm_num))
  have hDp (i : Fin 2) : IsPeriodic l (D i) := by
    intro b hb x
    have he : (fun x => f (x + b)) = f := funext (hp b hb)
    change fderiv ℝ f (x + b) (e i) = fderiv ℝ f x (e i)
    rw [← fderiv_comp_add_right b, he]
  have hessian (i : Fin 2) (x : Plane) :
      iteratedFDeriv ℝ 2 f x ![e i, e i] = fderiv ℝ (D i) x (e i) := by
    rw [iteratedFDeriv_two_apply]
    have hd := (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable one_ne_zero x
    have ha := (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x hd.hasFDerivAt
    change HasFDerivAt (D i) _ x at ha
    rw [ha.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rfl
  have hint (i : Fin 2) : IntegrableOn (fun x => fderiv ℝ (D i) x (e i)) (cell l) :=
    (((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp ((hD i).continuous_fderiv (by norm_num))
      ).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) l.toReal)).mono_set
        (KPZ.cell_subset_ball hl hlt)
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e, hessian]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp only [directional_cell_integral hl hlt (hD _) (hDp _) _, Finset.sum_const_zero]

/-- A Borel representative of the Laplacian, evaluated only on smooth heights. -/
public noncomputable def heightLaplacian (p : Height × Plane) : ℝ :=
  ∑ i : Fin 2, FlowExistence.spatialJet 2 p.1 p.2 ![planarBasis i, planarBasis i]

public theorem measurable_heightLaplacian : Measurable heightLaplacian := by
  apply Finset.measurable_sum
  intro i _
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Plane) ℝ
    ![planarBasis i, planarBasis i]).continuous.measurable.comp
    (continuous_eval.measurable.comp
      (((FlowExistence.measurable_spatialJet 2).comp measurable_fst).prodMk measurable_snd))

public theorem heightLaplacian_eq {h : Height} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Plane) :
    heightLaplacian (h,x) = Δ (h : Plane → ℝ) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ planarBasis]
  simp only [heightLaplacian, FlowExistence.spatialJet_apply 2 hh]

/-- Measurable squared gradient of a height at a point. -/
@[expose] public noncomputable def gradientSq (p : Height × Plane) : ℝ := ‖fderiv ℝ (p.1 : Plane → ℝ) p.2‖ ^ 2

public theorem measurable_gradientSq : Measurable gradientSq :=
  flowWeak_measurable_fderiv.norm.pow_const 2

/-- Translation of an initial height by a spatial vector. -/
@[expose] public noncomputable def translateHeight (x : Plane) (h : Height) : Height :=
  h.comp ⟨AffineIsometryEquiv.constVAdd ℝ Plane x,
    (AffineIsometryEquiv.constVAdd ℝ Plane x).continuous⟩

public theorem translateHeight_apply (x : Plane) (h : Height) (y : Plane) :
    translateHeight x h y = h (y + x) := by
  change h (x + y) = h (y + x)
  rw [add_comm]

private theorem measurable_translateHeight (x : Plane) : Measurable (translateHeight x) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro y
  simp only [translateHeight_apply]
  exact ContinuousMap.measurable_eval _

public theorem translateHeight_law {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {μ : Measure Height}
    (hI : StationaryInvariance.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hμ : IsStationaryLaw η d v l μ) (x : Plane) :
    μ.map (translateHeight x) = μ := by
  apply (hI η d v l hd hv hdl hlt μ hμ).2 (AffineIsometryEquiv.constVAdd ℝ Plane x)
  intro y z
  change y - z ∈ lattice l ↔ (x + y) - (x + z) ∈ lattice l
  rw [add_sub_add_left_eq_sub]

public theorem gradientSq_translate (h : Height) (x : Plane) :
    gradientSq (translateHeight x h, 0) = gradientSq (h,x) := by
  simp only [gradientSq, show (translateHeight x h : Plane → ℝ) = fun y => h (y + x)
    from funext (translateHeight_apply x h), fderiv_comp_add_right, zero_add]

private theorem heightLaplacian_translate {h : Height} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Plane) :
    heightLaplacian (translateHeight x h, 0) = heightLaplacian (h,x) := by
  have he : (translateHeight x h : Plane → ℝ) = fun y => h (y + x) := funext (translateHeight_apply x h)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (translateHeight x h : Plane → ℝ) := by
    rw [he]
    exact hh.comp (contDiff_id.add contDiff_const)
  rw [heightLaplacian_eq hsm, heightLaplacian_eq hh, he,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ planarBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ planarBasis]
  simp only [iteratedFDeriv_comp_add_right, zero_add]

/-- Spatial averaging the expectation of a uniformly dominated translation-covariant observable. -/
public theorem expected_cell {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {μ : Measure Height} [IsProbabilityMeasure μ] {f : Height × Plane → ℝ} (hf : Measurable f)
    {M : Height → ℝ} (hM : Integrable M μ) (hbound : ∀ᵐ h ∂μ, ∀ x, ‖f (h,x)‖ ≤ M h)
    (hlaw : ∀ x, μ.map (translateHeight x) = μ)
    (hcov : ∀ x, ∀ᵐ h ∂μ, f (translateHeight x h, 0) = f (h,x)) :
    Integrable (fun h => f (h,0)) μ ∧ Integrable (fun h => cellMean l (fun x => f (h,x))) μ ∧
      (∫ h, cellMean l (fun x => f (h,x)) ∂μ) = ∫ h, f (h,0) ∂μ := by
  let ρ := (volume : Measure Plane).restrict (cell l)
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  have hvol : ρ.real univ = l.toReal ^ 2 := by
    have hv : volume (cell l) = ENNReal.ofReal l.toReal ^ 2 := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
      exact Tools.volume_cell hL
    simp only [ρ, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le]
  have : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [show ρ univ = volume (cell l) by
      simp only [ρ, Measure.restrict_apply MeasurableSet.univ, univ_inter]]
    exact (measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt (isCompact_closedBall _
      _).measure_lt_top
  have hf0 : Measurable (fun h : Height => f (h,0)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hi : Integrable f (μ.prod ρ) := by
    refine (hM.comp_fst ρ).mono' hf.aestronglyMeasurable ?_
    have hb := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ρ)).ae hbound
    filter_upwards [hb] with p hp
    exact hp p.2
  have hx (x : Plane) : (∫ h, f (h,x) ∂μ) = ∫ h, f (h,0) ∂μ := by
    rw [← integral_congr_ae (hcov x)]
    have he := integral_map (measurable_translateHeight x).aemeasurable hf0.aestronglyMeasurable
      (μ := μ)
    rw [hlaw x] at he
    exact he.symm
  refine ⟨hM.mono' hf0.aestronglyMeasurable (hbound.mono fun h hh => hh 0),
    hi.integral_prod_left.const_mul _, ?_⟩
  change (∫ h, (l.toReal ^ 2)⁻¹ * ∫ x, f (h,x) ∂ρ ∂μ) = _
  rw [integral_const_mul, ← integral_prod _ hi, integral_prod_symm _ hi]
  simp only [hx, integral_const, hvol, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hL.ne'), one_mul]

/-- The expected Laplacian vanishes for a translation-covariant family of smooth periodic heights. -/
public theorem expected_laplacian_zero {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {μ : Measure Height} [IsProbabilityMeasure μ] {U : Height → Height} (hU : Measurable U)
    (hUs : ∀ᵐ h ∂μ, ContDiff ℝ (⊤ : ℕ∞) (U h : Plane → ℝ) ∧ IsPeriodic l (U h))
    {M : Height → ℝ} (hM : Integrable M μ)
    (hbound : ∀ᵐ h ∂μ, ∀ x, ‖heightLaplacian (U h,x)‖ ≤ M h)
    (hlaw : ∀ x, μ.map (translateHeight x) = μ)
    (hcov : ∀ x, ∀ᵐ h ∂μ, U (translateHeight x h) = translateHeight x (U h)) :
    Integrable (fun h => heightLaplacian (U h,0)) μ ∧ ∫ h, heightLaplacian (U h,0) ∂μ = 0 := by
  let f (p : Height × Plane) := heightLaplacian (U p.1,p.2)
  have hf : Measurable f := measurable_heightLaplacian.comp ((hU.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hi, _, he⟩ := expected_cell hl hlt hf hM hbound hlaw (fun x => by
    filter_upwards [hcov x, hUs] with h hh hs
    change heightLaplacian (U (translateHeight x h),0) = heightLaplacian (U h,x)
    rw [hh, heightLaplacian_translate hs.1])
  refine ⟨hi, he.symm.trans ?_⟩
  have hz : (fun h => cellMean l (fun x => f (h,x))) =ᵐ[μ] 0 := by
    filter_upwards [hUs] with h hh
    simp only [cellMean, f, heightLaplacian_eq hh.1, laplacian_cell_integral hl hlt
      (hh.1.of_le (by simp)) hh.2, mul_zero, Pi.zero_apply]
  rw [integral_congr_ae hz, integral_zero']

end KPZ.ValueProof
