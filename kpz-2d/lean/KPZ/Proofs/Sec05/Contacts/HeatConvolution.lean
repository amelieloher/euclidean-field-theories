module

public import KPZ.Proofs.Sec05.Contacts.HeatProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import KPZ.Proofs.Sec05.Contacts.HeatIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Compact convolution of the product subsolutions

Integrating the product kernel against nonnegative data supported away from
the wall gives a classical free heat subsolution for positive elapsed time.
-/

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Topology

namespace KPZ.Contacts

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Continuous-source convolution of the heat comparison kernel. -/
@[expose] public noncomputable def contactHeatConvolution (α : J → ℝ) (C : ℝ)
    (K : Set (J → Plane)) (g : (J → Plane) → ℝ) (p : ℝ × (J → Plane)) : ℝ :=
  ∫ y in K, contactHeatProduct α C p.1 p.2 y * g y

omit [DecidableEq J] in
public theorem contactHeatConvolution_contDiffOn {α : J → ℝ} (hα : ∀ j, 0 < α j)
    (C : ℝ) {K : Set (J → Plane)} (hK : IsCompact K) {g : (J → Plane) → ℝ}
    (hg : ContinuousOn g K) :
    ContDiffOn ℝ 2 (contactHeatConvolution α C K g) (Ioi 0 ×ˢ univ) :=
  (contact_weightedKernel_derivatives (isOpen_Ioi.prod isOpen_univ) hK
    (contactHeatProduct_contDiffOn hα C) hg).1

private theorem continuous_slice_hessian {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane → Y → ℝ} (hf : ContDiff ℝ 2 f.uncurry) (x v w : Plane) :
    Continuous (fun y => (fderiv ℝ (fderiv ℝ (fun z => f z y)) x) v w) := by
  let F' (p : Plane × Y) :=
    (fderiv ℝ f.uncurry p).comp (ContinuousLinearMap.inl ℝ Plane Y)
  let F'' (p : Plane × Y) :=
    (fderiv ℝ F' p).comp (ContinuousLinearMap.inl ℝ Plane Y)
  have hc' : ContDiff ℝ 1 F' :=
    ((ContinuousLinearMap.compL ℝ Plane (Plane × Y) ℝ).flip
      (ContinuousLinearMap.inl ℝ Plane Y)).contDiff.comp (hf.fderiv_right (by norm_num))
  have hc'' : Continuous F'' :=
    ((ContinuousLinearMap.compL ℝ Plane (Plane × Y) (Plane →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.inl ℝ Plane Y)).continuous.comp (hc'.continuous_fderiv (by norm_num))
  have hlin (p : Plane) (y : Y) :
      HasFDerivAt (fun z : Plane => (z, y)) (ContinuousLinearMap.inl ℝ Plane Y) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const y p)
  have he (y : Y) :
      fderiv ℝ (fderiv ℝ (fun z => f z y)) x = F'' (x, y) := by
    have hh : fderiv ℝ (fun z => f z y) = fun z => F' (z, y) := by
      funext z
      exact (((hf.differentiable (by norm_num) (z, y)).hasFDerivAt).comp z (hlin z y)).fderiv
    rw [hh]
    exact (((hc'.differentiable (by norm_num) (x, y)).hasFDerivAt).comp x (hlin x y)).fderiv
  simp only [he]
  exact ((hc''.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const).clm_apply
    continuous_const

private theorem comm_laplacian {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [SecondCountableTopologyEither Y ℝ]
    [SecondCountableTopologyEither Y (Plane →L[ℝ] ℝ)]
    [SecondCountableTopologyEither Y (Plane →L[ℝ] Plane →L[ℝ] ℝ)]
    {μ : Measure Y} [IsLocallyFiniteMeasure μ]
    {K : Set Y} (hK : IsCompact K)
    {f : Plane → Y → ℝ} (hf : ContDiff ℝ 2 f.uncurry)
    {g : Y → ℝ} (hg : ContinuousOn g K) (x : Plane) :
    (Δ (fun z => ∫ y in K, f z y * g y ∂μ) x) =
      ∫ y in K, g y * Δ (fun z => f z y) x ∂μ := by
  let B : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ B, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum]
  have h := (contact_weightedKernel_derivatives (μ := μ) isOpen_univ hK
    (show ContDiffOn ℝ 2 f.uncurry (univ ×ˢ univ) from hf.contDiffOn) hg).2 x (mem_univ x)
  simp_rw [h.2]
  rw [integral_finsetSum]
  intro j _
  exact (hg.mul (continuous_slice_hessian hf x (B j) (B j)).continuousOn).integrableOn_compact hK

/-- The spatial operator can be taken inside the compact convolution. -/
private theorem contactHeatConvolution_diffusion {α : J → ℝ} (hα : ∀ j, 0 < α j)
    (C : ℝ) {K : Set (J → Plane)} (hK : IsCompact K) {g : (J → Plane) → ℝ}
    (hg : ContinuousOn g K) {t : ℝ} (ht : 0 < t) (x : J → Plane) :
    contactPiDiffusion α (fun z => contactHeatConvolution α C K g (t, z)) x =
      ∫ y in K, contactPiDiffusion α (fun z => contactHeatProduct α C t z y) x * g y := by
  let F (j : J) (z : Plane) (y : J → Plane) :=
    contactHeatProduct α C t (Function.update x j z) y
  have hF (j : J) : ContDiff ℝ 2 (F j).uncurry := by
    have hu : ContDiff ℝ 2 (fun p : Plane × (J → Plane) => Function.update x j p.1) := by
      apply contDiff_pi.mpr
      intro i
      by_cases h : i = j
      · subst i
        simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne h]
        exact contDiff_const
    refine contDiffOn_univ.mp ((contactHeatProduct_contDiffOn hα C).comp
      (((contDiff_const.prodMk hu).prodMk contDiff_snd).contDiffOn) ?_)
    exact fun _ _ => ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
  have he (j : J) :
      Δ (fun z => contactHeatConvolution α C K g (t, Function.update x j z)) (x j) =
        ∫ y in K, g y * Δ (fun z => F j z y) (x j) :=
    comm_laplacian hK (hF j) hg (x j)
  unfold contactPiDiffusion
  simp_rw [he, ← integral_const_mul, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards with y
    change α j * (g y * Δ (fun z => F j z y) (x j)) = _
    ring
  · intro j _
    have hc : Continuous (fun y => Δ (fun z => F j z y) (x j)) := by
      simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact continuous_finsetSum _ fun _ _ => continuous_slice_hessian (hF j) _ _ _
    exact ((continuousOn_const.mul hc.continuousOn).mul hg).integrableOn_compact hK

/-- The integrated kernels give a classical subsolution at positive times. -/
public theorem contactHeatConvolution_subsolution {α : J → ℝ} (hα : ∀ j, 0 < α j)
    {C : ℝ} (hC : ∀ x : Plane, ‖x‖ < 3 / 4 → -C * contactHeatCutoff x ≤ Δ contactHeatCutoff x)
    {K : Set (J → Plane)} (hK : IsCompact K)
    (hy : ∀ y ∈ K, ∀ j, ‖y j‖ ≤ 9 / 16) {g : (J → Plane) → ℝ}
    (hg : ContinuousOn g K) (hn : ∀ y ∈ K, 0 ≤ g y)
    {t : ℝ} (ht : 0 < t) (x : J → Plane) (hx : ∀ j, ‖x j‖ < 3 / 4) :
    ∃ D : ℝ, HasDerivAt (fun s => contactHeatConvolution α C K g (s, x)) D t ∧
      D ≤ contactPiDiffusion α (fun z => contactHeatConvolution α C K g (t, z)) x := by
  let f (s : ℝ) (y : J → Plane) := contactHeatProduct α C s x y
  let D (s : ℝ) (y : J → Plane) := (fderiv ℝ f.uncurry (s, y)) (1, 0)
  have ho : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (J → Plane))) := isOpen_Ioi.prod isOpen_univ
  have hf : ContDiffOn ℝ 2 f.uncurry (Ioi 0 ×ˢ univ) :=
    (contactHeatProduct_contDiffOn hα C).comp
      (((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn)
      fun _ hp => ⟨⟨hp.1, mem_univ _⟩, mem_univ _⟩
  have hd (s : ℝ) (hs : 0 < s) (y : J → Plane) : HasDerivAt (fun u => f u y) (D s y) s := by
    have hh : HasDerivAt (fun u : ℝ => (u, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hm : (s, y) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (J → Plane)) := ⟨hs, mem_univ _⟩
    exact ((hf.contDiffAt (ho.mem_nhds hm)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s hh
  have hc : ContinuousOn D.uncurry (Ioi 0 ×ˢ univ) :=
    (hf.continuousOn_fderiv_of_isOpen ho (by norm_num)).clm_apply continuousOn_const
  have hD (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun u => contactHeatConvolution α C K g (u, x))
        (∫ y in K, D s y * g y) s := by
    let L := (ContinuousLinearMap.toSpanSingletonCLE : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ))
    have hg' : ContinuousOn (fun p : ℝ × (J → Plane) => g p.2) (Ioi 0 ×ˢ K) :=
      hg.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    let A (u : ℝ) (y : J → Plane) := L (D u y * g y)
    have hA : ContinuousOn A.uncurry (Ioi 0 ×ˢ K) :=
      L.continuous.comp_continuousOn ((hc.mono (prod_mono Subset.rfl (subset_univ _))).mul hg')
    have hF : ContinuousOn (fun p : ℝ × (J → Plane) => f p.1 p.2 * g p.2) (Ioi 0 ×ˢ K) :=
      (hf.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))).mul hg'
    have h := contact_hasFDerivAt_setIntegral isOpen_Ioi hK hF hA
      (fun z hz y _ => ((hd z hz y).mul_const (g y)).hasFDerivAt) (μ := volume) hs
    have hi : IntegrableOn (A s) K :=
      (hA.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hh => ⟨hs, hh⟩)).integrableOn_compact hK
    have hd' := h.hasDerivAt
    rw [ContinuousLinearMap.integral_apply hi] at hd'
    change HasDerivAt _ (∫ y in K, ContinuousLinearMap.toSpanSingleton ℝ (D s y * g y) 1) s at hd'
    change HasDerivAt (fun z => ∫ y in K, f z y * g y) _ s
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hd'
  refine ⟨_, hD t ht, ?_⟩
  rw [contactHeatConvolution_diffusion hα C hK hg ht x]
  have h₀ : IntegrableOn (fun y => D t y * g y) K := by
    apply ContinuousOn.integrableOn_compact hK
    exact (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)).mul hg
  have h₁ : IntegrableOn (fun y =>
      contactPiDiffusion α (fun z => contactHeatProduct α C t z y) x * g y) K := by
    apply ContinuousOn.integrableOn_compact hK
    apply ContinuousOn.mul _ hg
    apply (continuous_finsetSum _ fun j _ => continuous_const.mul ?_).continuousOn
    let F (z : Plane) (y : J → Plane) := contactHeatProduct α C t (Function.update x j z) y
    have hf' : ContDiff ℝ 2 F.uncurry := by
      have hu : ContDiff ℝ 2 (fun p : Plane × (J → Plane) => Function.update x j p.1) := by
        apply contDiff_pi.mpr
        intro i
        by_cases h : i = j
        · subst i
          simp only [Function.update_self]
          fun_prop
        · simp only [Function.update_of_ne h]
          exact contDiff_const
      refine contDiffOn_univ.mp ((contactHeatProduct_contDiffOn hα C).comp
        (((contDiff_const.prodMk hu).prodMk contDiff_snd).contDiffOn) ?_)
      exact fun _ _ => ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
    change Continuous (fun y => Δ (fun z => F z y) (x j))
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact continuous_finsetSum _ fun _ _ => continuous_slice_hessian hf' _ _ _
  apply integral_mono_ae h₀ h₁
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hky
  obtain ⟨D', hD', hle⟩ := contactHeatProduct_derivative hα ht hC hx (hy y hky)
  have hh : D t y = D' := (hd t ht y).unique hD'
  exact mul_le_mul_of_nonneg_right (hh ▸ hle) (hn y hky)

end KPZ.Contacts
