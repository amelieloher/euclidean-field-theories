module

public import SigmaModel.Proofs.Bg.Lattice.HeatDerivatives.Spatial
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Time differentiation for `PlaneHeatDerivatives`

The heat flow of L496–L504 has diffusivity one. Its time derivative is the Laplacian
with Mathlib's sign, as required for the backward equation in L7902 and L8186.
-/

public section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology

namespace SigmaModel.Bg
namespace HeatDerivatives

private theorem density_hasFDerivAt (z : Amb 2) :
    HasFDerivAt density ((-density z / 2) • innerSL ℝ z) z := by
  have h := ((hasFDerivAt_id z).norm_sq.const_mul (-(4 : ℝ)⁻¹)).exp.const_mul
    ((4 * Real.pi)⁻¹)
  have he (w : Amb 2) : -(4 : ℝ)⁻¹ * ‖w‖ ^ 2 = -‖w‖ ^ 2 / 4 := by ring
  convert h using 1
  · funext y
    simp [density, planeHeatKernel, he]
  · ext v
    simp [density, planeHeatKernel, he, smul_eq_mul]
    ring

private theorem norm_fderiv_apply_le {f : Amb 2 → ℝ} {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B) (x v : Amb 2) :
    ‖fderiv ℝ f x v‖ ≤ B * ‖v‖ := by
  have h := (iteratedFDeriv ℝ 1 f x).le_opNorm (fun _ => v)
  rw [iteratedFDeriv_one_apply, Fin.prod_univ_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg v))

private theorem norm_second_apply_le {f : Amb 2 → ℝ} {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B) (x v : Amb 2) (hv : ‖v‖ = 1) :
    ‖iteratedFDeriv ℝ 2 f x (fun _ => v)‖ ≤ B := by
  simpa only [hv, Finset.prod_const_one, mul_one] using
    ((iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ => v)).trans
      (mul_le_mul_of_nonneg_right (hB x) (by positivity))

private theorem scaled_fderiv_direction {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    (a : ℝ) (x v z : Amb 2) :
    fderiv ℝ (fun w => fderiv ℝ f (x + a • w) v) z v =
      a * iteratedFDeriv ℝ 2 f (x + a • z) (fun _ => v) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Amb 2) ℝ (fun _ => v)
  have hlin : HasFDerivAt (fun w : Amb 2 => x + a • w)
      (a • ContinuousLinearMap.id ℝ (Amb 2)) z := by
    simpa only [Pi.smul_apply, id_eq, add_comm] using
      ((hasFDerivAt_id z).const_smul a).add_const x
  have hd := (hf.ftaylorSeries.fderiv 1 (by decide) (x + a • z)).comp z hlin
  have he := L.hasFDerivAt.comp z hd
  have hf' : (fun w => L (ftaylorSeries ℝ f (x + a • w) 1)) =
      (fun w => fderiv ℝ f (x + a • w) v) := by
    funext w
    change iteratedFDeriv ℝ 1 f (x + a • w) (fun _ => v) = _
    exact iteratedFDeriv_one_apply (fun _ => v)
  rw [show (⇑L ∘ (fun y => ftaylorSeries ℝ f y 1) ∘ fun w => x + a • w) =
    (fun w => fderiv ℝ f (x + a • w) v) from hf'] at he
  rw [he.fderiv]
  change (iteratedFDeriv ℝ 2 f (x + a • z)).curryLeft (a • v) (fun _ => v) = _
  rw [map_smul, smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.curryLeft_apply]
  congr 1

private theorem integrable_density_direction {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B)
    (a : ℝ) (x v : Amb 2) (hv : ‖v‖ = 1) :
    Integrable (fun z : Amb 2 => density z * (inner ℝ v z * fderiv ℝ f (x + a • z) v)) := by
  let g := fun z : Amb 2 => fderiv ℝ f (x + a • z) v
  have hf' := hf.continuous_fderiv (by decide)
  have hg : Continuous g := by fun_prop
  have hgB (z : Amb 2) : ‖g z‖ ≤ B := by
    simpa only [g, hv, mul_one] using norm_fderiv_apply_le hB (x + a • z) v
  change Integrable (fun z : Amb 2 => density z * (inner ℝ v z * g z))
  refine (integrable_density_norm.mul_const B).mono'
    (Continuous.aestronglyMeasurable
      (continuous_density.mul ((by fun_prop : Continuous (fun z => inner ℝ v z)).mul hg)))
    (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (density_nonneg z), norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (density_nonneg z)
  exact mul_le_mul (by simpa only [hv, one_mul] using norm_inner_le_norm v z)
    (hgB z) (norm_nonneg _) (norm_nonneg _)

private theorem integrate_direction_by_parts {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (a : ℝ) (x v : Amb 2) (hv : ‖v‖ = 1) :
    (∫ z : Amb 2, density z * (inner ℝ v z * fderiv ℝ f (x + a • z) v)) =
      (2 * a) * ∫ z : Amb 2, density z * iteratedFDeriv ℝ 2 f (x + a • z) (fun _ => v) := by
  let g := fun z : Amb 2 => fderiv ℝ f (x + a • z) v
  let q := fun z : Amb 2 => iteratedFDeriv ℝ 2 f (x + a • z) (fun _ => v)
  have hf' := hf.continuous_fderiv (by decide)
  have hf₂ := hf.continuous_iteratedFDeriv (m := 2) (by decide)
  have hg : Continuous g := by fun_prop
  have hq : Continuous q := by fun_prop
  have hgB (z : Amb 2) : ‖g z‖ ≤ B := by
    simpa only [g, hv, mul_one] using norm_fderiv_apply_le (hB 1 (by decide)) (x + a • z) v
  have hqB (z : Amb 2) : ‖q z‖ ≤ B :=
    norm_second_apply_le (hB 2 (by decide)) _ _ hv
  have hd (z : Amb 2) : fderiv ℝ density z v = (-density z / 2) * inner ℝ v z := by
    rw [(density_hasFDerivAt z).fderiv]
    simp [real_inner_comm z v, smul_eq_mul]
  have hgi := integrable_density_direction hf (hB 1 (by decide)) a x v hv
  have hdg (z : Amb 2) : fderiv ℝ g z v = a * q z := scaled_fderiv_direction hf a x v z
  have hleft (z : Amb 2) : density z * fderiv ℝ g z v = a * (density z * q z) := by
    rw [hdg]
    ring
  have hright (z : Amb 2) : fderiv ℝ density z v * g z =
      -(1 / 2) * (density z * (inner ℝ v z * g z)) := by rw [hd]; ring
  have intLeft : Integrable (fun z => fderiv ℝ density z v * g z) := by
    simp_rw [hright]
    exact hgi.const_mul _
  have intRight : Integrable (fun z => density z * fderiv ℝ g z v) := by
    simp_rw [hleft]
    exact (integrable_density_smul hq hqB).const_mul _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable intLeft intRight
    (show Integrable (fun z => density z * g z) from integrable_density_smul hg hgB)
    (fun z _ => (density_hasFDerivAt z).differentiableAt)
    (fun z _ => by
      have hg' := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
      exact ((hg'.differentiableAt.comp z (by fun_prop)).clm_apply
        (differentiableAt_const v)))
  simp_rw [hleft, hright, integral_const_mul] at h
  change (∫ z, density z * (inner ℝ v z * g z)) = (2 * a) * ∫ z, density z * q z
  linarith only [h]

private noncomputable def basis : OrthonormalBasis (Fin 2) ℝ (Amb 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ

private theorem laplacian_eq_trace (f : Amb 2 → ℝ) (x : Amb 2) :
    laplacianWithin f univ x = ∑ i, iteratedFDeriv ℝ 2 f x (fun _ => basis i) := by
  rw [laplacianWithin_univ, laplacian_eq_iteratedFDeriv_orthonormalBasis f basis]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem integrable_density_trace_term {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ B) (x : Amb 2) (a : ℝ) (i : Fin 2) :
    Integrable (fun z : Amb 2 => density z * iteratedFDeriv ℝ 2 f (x + a • z)
      (fun _ => basis i)) := by
  have hc := hf.continuous_iteratedFDeriv (m := 2) (by decide)
  exact integrable_density_smul (by fun_prop)
    (fun z => norm_second_apply_le hB _ _ (basis.orthonormal.norm_eq_one i))

private theorem scaled_laplacian {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (x : Amb 2) :
    laplacianWithin (planeHeat t f) univ x =
      ∫ z : Amb 2, density z * laplacianWithin f univ (x + Real.sqrt t • z) := by
  simp_rw [laplacian_eq_trace, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_density_trace_term hf (hB 2 (by decide))
    x (Real.sqrt t) i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(planeHeat_contDiff_and_iteratedFDeriv hf hB ht).2 2 (by decide) x]
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Amb 2) ℝ (fun _ => basis i)
  have hc := hf.continuous_iteratedFDeriv (m := 2) (by decide)
  have hInt : Integrable (fun z : Amb 2 => density z • iteratedFDeriv ℝ 2 f
      (x + Real.sqrt t • z)) :=
    integrable_density_smul (hc.comp (by fun_prop)) (fun _ => hB _ (by decide) _)
  change L (∫ z : Amb 2, density z • iteratedFDeriv ℝ 2 f (x + Real.sqrt t • z)) = _
  rw [← L.integral_comp_comm hInt]
  simp [L, smul_eq_mul]

private theorem scaled_integral_by_parts {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (a : ℝ) (x : Amb 2) :
    (∫ z : Amb 2, density z * fderiv ℝ f (x + a • z) z) =
      (2 * a) * ∫ z : Amb 2, density z * laplacianWithin f univ (x + a • z) := by
  have hsum (z : Amb 2) : ∑ i, inner ℝ (basis i) z • basis i = z := by
    simpa only [basis.repr_apply_apply] using basis.sum_repr z
  have hintegrand (z : Amb 2) : density z * fderiv ℝ f (x + a • z) z =
      ∑ i, density z * (inner ℝ (basis i) z * fderiv ℝ f (x + a • z) (basis i)) := by
    calc
      _ = density z * fderiv ℝ f (x + a • z) (∑ i, inner ℝ (basis i) z • basis i) :=
        congrArg (fun y => density z * fderiv ℝ f (x + a • z) y) (hsum z).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  simp_rw [hintegrand, laplacian_eq_trace, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_density_direction hf (hB 1 (by decide))
      a x _ (basis.orthonormal.norm_eq_one i)),
    integral_finsetSum _ (fun i _ => integrable_density_trace_term hf (hB 2 (by decide)) x a i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    integrate_direction_by_parts hf hB a x _ (basis.orthonormal.norm_eq_one i)

private theorem hasDerivAt_scaledIntegral {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) (a : ℝ) (x : Amb 2) :
    HasDerivAt (fun b : ℝ => ∫ z : Amb 2, density z * f (x + b • z))
      (∫ z : Amb 2, density z * fderiv ℝ f (x + a • z) z) a := by
  let F' := fun b : ℝ => fun z : Amb 2 => density z * fderiv ℝ f (x + b • z) z
  have hf' := hf.continuous_fderiv (by decide)
  have hc' : Continuous (F' a) :=
    continuous_density.mul (by fun_prop : Continuous (fun z : Amb 2 => fderiv ℝ f (x + a • z) z))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (F' := F')
    (Eventually.of_forall fun b => (continuous_density.mul
      (hf.continuous.comp (by fun_prop))).aestronglyMeasurable)
    (integrable_density_smul (hf.continuous.comp (by fun_prop)) (fun z => by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hB 0 (by decide) _))
    hc'.aestronglyMeasurable
    (ae_of_all _ fun z b _ => ?_) (integrable_density_norm.mul_const B)
    (ae_of_all _ fun z b _ => ?_)).2
  · simp only [F', norm_mul, Real.norm_of_nonneg (density_nonneg z), mul_assoc,
      mul_comm ‖z‖ B]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_apply_le (hB 1 (by decide)) _ _)
      (density_nonneg z)
  · have hlin : HasDerivAt (fun c : ℝ => x + c • z) z b := by
      simpa using ((hasDerivAt_id b).smul_const z).const_add x
    exact ((hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt b hlin).const_mul _

private theorem hasDerivAt_heat_pos {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (x : Amb 2) :
    HasDerivAt (fun v => planeHeat v f x) (laplacianWithin (planeHeat t f) univ x) t := by
  have hd := (hasDerivAt_scaledIntegral hf hB (Real.sqrt t) x).comp t
    (Real.hasDerivAt_sqrt ht.ne')
  rw [scaled_integral_by_parts hf hB, ← scaled_laplacian hf hB ht.le] at hd
  have hs : 2 * Real.sqrt t ≠ 0 := by positivity
  have hh : (2 * Real.sqrt t * laplacianWithin (planeHeat t f) univ x) *
      (1 / (2 * Real.sqrt t)) = laplacianWithin (planeHeat t f) univ x := by
    field_simp [hs]
  rw [hh] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with v hv
  exact planeHeat_eq_scaled f x (show 0 < v from hv).le

private theorem continuous_scaledIntegral {g : Amb 2 → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) (x : Amb 2) :
    Continuous (fun t : ℝ => ∫ z : Amb 2, density z * g (x + Real.sqrt t • z)) := by
  apply continuous_of_dominated (F := fun t z => density z * g (x + Real.sqrt t • z))
    (bound := fun z => density z * B)
  · exact fun t => (continuous_density.mul (hg.comp (by fun_prop))).aestronglyMeasurable
  · exact fun t => ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_of_nonneg (density_nonneg z)]
      exact mul_le_mul_of_nonneg_left (hB _) (density_nonneg z)
  · exact integrable_density.mul_const B
  · exact ae_of_all _ fun z => continuous_const.mul (hg.comp (by fun_prop))

private theorem hasDerivWithinAt_heat_zero {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B) (x : Amb 2) :
    HasDerivWithinAt (fun v => planeHeat v f x) (laplacianWithin f univ x) (Ici 0) 0 := by
  have hcont := continuous_scaledIntegral hf.continuous (fun y => by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact hB 0 (by decide) y) x
  have hzero := planeHeat_eq_scaled f x (t := 0) le_rfl
  have hlap : Continuous (laplacianWithin f univ) := by
    have hc := hf.continuous_iteratedFDeriv (m := 2) (by decide)
    have hTrace : laplacianWithin f univ =
        fun y => ∑ i, iteratedFDeriv ℝ 2 f y (fun _ => basis i) :=
      funext (laplacian_eq_trace f)
    rw [hTrace]
    exact continuous_finsetSum _ fun i _ => by fun_prop
  have hlapB (y : Amb 2) : ‖laplacianWithin f univ y‖ ≤ 2 * B := by
    rw [laplacian_eq_trace]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 2, B := Finset.sum_le_sum fun i _ =>
        norm_second_apply_le (hB 2 (by decide)) _ _ (basis.orthonormal.norm_eq_one i)
      _ = _ := by simp [nsmul_eq_mul]
  have hcLap := continuous_scaledIntegral hlap hlapB x
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun v hv => by
      have hd := hasDerivAt_heat_pos hf hB (show 0 < v from hv) x
      exact hd.differentiableAt.differentiableWithinAt)
    (hcont.continuousWithinAt.congr
      (fun v hv => planeHeat_eq_scaled f x (show 0 < v from hv).le) hzero)
    self_mem_nhdsWithin ?_
  have hEq : (fun v => deriv (fun t => planeHeat t f x) v) =ᶠ[𝓝[Ioi 0] 0]
      (fun v => ∫ z : Amb 2, density z * laplacianWithin f univ (x + Real.sqrt v • z)) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : 0 < v := hv
    exact (hasDerivAt_heat_pos hf hB hv' x).deriv.trans (scaled_laplacian hf hB hv'.le x)
  have hlim := hcLap.continuousWithinAt (s := Ioi 0) (x := 0)
  change Tendsto _ (𝓝[Ioi 0] 0)
    (𝓝 (∫ z : Amb 2, density z * laplacianWithin f univ (x + Real.sqrt 0 • z))) at hlim
  rw [show (∫ z : Amb 2, density z * laplacianWithin f univ (x + Real.sqrt 0 • z)) =
      laplacianWithin f univ x by simp [integral_mul_const, integral_density]] at hlim
  exact hlim.congr' hEq.symm

theorem hasDerivWithinAt_planeHeat {f : Amb 2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (x : Amb 2) :
    HasDerivWithinAt (fun v => planeHeat v f x) (laplacianWithin (planeHeat t f) univ x)
      (Ici 0) t := by
  rcases ht.eq_or_lt with rfl | ht
  · have h : planeHeat 0 f = f := by funext y; simp [planeHeat]
    rw [h]
    exact hasDerivWithinAt_heat_zero hf hB x
  · exact (hasDerivAt_heat_pos hf hB ht x).hasDerivWithinAt

end HeatDerivatives

open HeatDerivatives in
theorem PlaneHeatDerivatives.proof : PlaneHeatDerivatives.Stmt := by
  refine ⟨weightConstant, weightConstant_pos, ?_⟩
  intro f hf B hB₀ hB
  have hu := unweighted_derivative_bound hB
  exact ⟨fun _ ht => ⟨(planeHeat_contDiff_and_iteratedFDeriv hf hu ht).1,
    fun _ hj x => weighted_spatial_bound hf hB₀ hB ht hj x⟩,
    fun _ x ht => hasDerivWithinAt_planeHeat hf hu ht x⟩

end SigmaModel.Bg

