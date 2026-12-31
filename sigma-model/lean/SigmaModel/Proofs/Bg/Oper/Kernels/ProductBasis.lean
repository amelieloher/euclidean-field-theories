module

public import SigmaModel.Proofs.Bg.Oper.Kernels.Adjoint
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# HSKernelNorm and HSKernelPairing (L2779, L3231–L3234, L7297–L7300)

Finite-measure rectangle tests separate square-integrable kernels. This gives completeness of
the product basis, including when the component bases have uncountable index types.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SigmaModel.Bg.KernelProof

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] in
private theorem integrableOn_finiteRectangle {k : X × Y → ℂ}
    (hk : MemLp k 2 (μ.prod ν)) {s : Set X} {t : Set Y} (hs : μ s ≠ ⊤) (ht : ν t ≠ ⊤) :
    IntegrableOn k (s ×ˢ t) (μ.prod ν) := by
  refine (integrableOn_Lp_of_measure_ne_top (hk.toLp k) (by norm_num) ?_).congr
    (ae_restrict_of_ae hk.coeFn_toLp)
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top hs ht

private theorem setIntegral_kernel_eq_zero {k : X × Y → ℂ}
    (hk : MemLp k 2 (μ.prod ν)) (hzero : RepresentsKernel μ ν k 0)
    {s : Set X} {t : Set Y} (hs : μ s ≠ ⊤) (ht : ν t ≠ ⊤) (htm : MeasurableSet t) :
    ∫ p in s ×ˢ t, k p ∂μ.prod ν = 0 := by
  rw [setIntegral_prod _ (integrableOn_finiteRectangle hk hs ht)]
  let f : OperatorL2 ν := indicatorConstLp 2 htm ht (1 : ℂ)
  have hf : (f : Y → ℂ) =ᵐ[ν] t.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hz : ((0 : OperatorL2 ν →L[ℂ] OperatorL2 μ) f : X → ℂ) =ᵐ[μ] 0 := by
    simpa only [zero_apply] using Lp.coeFn_zero ℂ 2 μ
  refine (integral_congr_ae (ae_restrict_of_ae ?_)).trans (integral_zero _ _)
  filter_upwards [hzero f, hz] with x hx hzx
  change ((0 : OperatorL2 ν →L[ℂ] OperatorL2 μ) f) x = 0 at hzx
  rw [← integral_indicator htm, ← hzx, hx.2]
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  change f y = _ at hy
  by_cases hy' : y ∈ t <;> simp [hy, hy']

private theorem ae_eq_zero_on_rectangle {k : X × Y → ℂ}
    (hk : MemLp k 2 (μ.prod ν)) (hzero : RepresentsKernel μ ν k 0)
    {s : Set X} {t : Set Y} (htm : MeasurableSet t)
    (hs : μ s ≠ ⊤) (ht : ν t ≠ ⊤) :
    k =ᵐ[(μ.prod ν).restrict (s ×ˢ t)] 0 := by
  let ρ := (μ.prod ν).restrict (s ×ˢ t)
  have hki : Integrable k ρ := integrableOn_finiteRectangle hk hs ht
  have hz (a : Set X) (b : Set Y) (ha : MeasurableSet a) (hb : MeasurableSet b) :
      ρ.withDensityᵥ k (a ×ˢ b) = 0 := by
    rw [withDensityᵥ_apply hki (ha.prod hb), show ρ = _ from rfl,
      Measure.restrict_restrict (ha.prod hb), Set.prod_inter_prod]
    exact setIntegral_kernel_eq_zero hk hzero
      (ne_top_of_le_ne_top hs (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top ht (measure_mono inter_subset_right)) (hb.inter htm)
  apply hki.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
  rw [withDensityᵥ_zero]
  refine VectorMeasure.ext_of_generateFrom _ ?_ generateFrom_prod.symm isPiSystem_prod ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa using hz a b ha hb
  · simpa using hz univ univ MeasurableSet.univ MeasurableSet.univ

theorem ae_eq_zero_of_represents_zero {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν))
    (hzero : RepresentsKernel μ ν k 0) : k =ᵐ[μ.prod ν] 0 := by
  let r (ij : ℕ × ℕ) := spanningSets μ ij.1 ×ˢ spanningSets ν ij.2
  have hr : ⋃ ij, r ij = univ := by
    ext ⟨x, y⟩
    simp only [r, mem_iUnion, mem_prod, mem_univ, iff_true]
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets μ) x
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets ν) y
    exact ⟨(i, j), hi, hj⟩
  have h := (ae_restrict_iUnion_iff (μ := μ.prod ν) r (fun p => k p = 0)).mpr fun ij =>
    ae_eq_zero_on_rectangle hk hzero (measurableSet_spanningSets ν _)
      (measure_spanningSets_lt_top μ _).ne (measure_spanningSets_lt_top ν _).ne
  rwa [hr, Measure.restrict_univ] at h

private noncomputable def productVector (f : OperatorL2 μ) (g : OperatorL2 ν) :
    OperatorL2 (μ.prod ν) :=
  (memLp_prod_mul (Lp.memLp f) (Lp.memLp g).star).toLp (fun p => f p.1 * star (g p.2))

omit [SigmaFinite μ] in
private theorem productVector_coe (f : OperatorL2 μ) (g : OperatorL2 ν) :
    ⇑(productVector f g) =ᵐ[μ.prod ν] fun p => f p.1 * star (g p.2) :=
  MemLp.coeFn_toLp _

private theorem productVector_inner (f f' : OperatorL2 μ) (g g' : OperatorL2 ν) :
    ⟪productVector f g, productVector f' g'⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪g', g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def (f := f), L2.inner_def (f := g'), ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [productVector_coe f g, productVector_coe f' g'] with p hp hp'
  rw [hp, hp']
  simp only [RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
  ring

private theorem productVector_coefficient (f : OperatorL2 μ) (g : OperatorL2 ν)
    {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν))
    {A : OperatorL2 ν →L[ℂ] OperatorL2 μ} (hA : RepresentsKernel μ ν k A) :
    ⟪productVector f g, hk.toLp k⟫_ℂ = ⟪f, A g⟫_ℂ := by
  rw [L2.inner_def, inner_kernel hk hA]
  apply integral_congr_ae
  filter_upwards [productVector_coe f g, hk.coeFn_toLp] with p hp hkp
  rw [hp, hkp]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
  ring

omit [SigmaFinite μ] [SigmaFinite ν] in
private theorem basis_separates {ι : Type*} (e : HilbertBasis ι ℂ (OperatorL2 μ))
    {f : OperatorL2 μ} (h : ∀ i, ⟪e i, f⟫_ℂ = 0) : f = 0 := by
  apply e.repr.injective
  ext i
  simp [e.repr_apply_apply, h]

variable {ι κ : Type*}

private theorem productVector_orthonormal (d : HilbertBasis κ ℂ (OperatorL2 μ))
    (e : HilbertBasis ι ℂ (OperatorL2 ν)) :
    Orthonormal ℂ (fun ij : ι × κ => productVector (d ij.2) (e ij.1)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [productVector_inner, orthonormal_iff_ite.mp d.orthonormal,
    orthonormal_iff_ite.mp e.orthonormal]
  by_cases h₁ : i.1 = j.1
  · by_cases h₂ : i.2 = j.2
    · rw [ite_eq_left h₂, ite_eq_left h₁.symm, ite_eq_left (Prod.ext h₁ h₂), mul_one]
    · simp [Prod.ext_iff, h₁, h₂]
  · simp [Prod.ext_iff, h₁, Ne.symm h₁]

private theorem productVector_complete (d : HilbertBasis κ ℂ (OperatorL2 μ))
    (e : HilbertBasis ι ℂ (OperatorL2 ν)) :
    (Submodule.span ℂ (range (fun ij : ι × κ => productVector (d ij.2) (e ij.1))))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro K hK
  let k : X × Y → ℂ := K
  have hk : MemLp k 2 (μ.prod ν) := Lp.memLp K
  obtain ⟨A, hA, _⟩ := HSKernelOperator.proof X Y μ ν k hk
  have hAe (i : ι) : A (e i) = 0 := by
    apply basis_separates d
    intro j
    rw [← productVector_coefficient (d j) (e i) hk hA, Lp.toLp_coeFn K]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self (i, j))) hK
  have hAz : A = 0 := by
    ext f : 1
    have hf := (e.hasSum_repr f).mapL A
    simp only [map_smul, hAe, smul_zero] at hf
    exact hf.unique hasSum_zero
  rw [hAz] at hA
  rw [Submodule.mem_bot]
  exact Lp.ext ((ae_eq_zero_of_represents_zero hk hA).trans (Lp.coeFn_zero ℂ 2 _).symm)

/-- The orthonormal product basis, using conjugates in the input factor. -/
noncomputable def kernelProductBasis (d : HilbertBasis κ ℂ (OperatorL2 μ))
    (e : HilbertBasis ι ℂ (OperatorL2 ν)) : HilbertBasis (ι × κ) ℂ (OperatorL2 (μ.prod ν)) :=
  HilbertBasis.mkOfOrthogonalEqBot (productVector_orthonormal d e) (productVector_complete d e)

theorem kernelProductBasis_coefficient (d : HilbertBasis κ ℂ (OperatorL2 μ))
    (e : HilbertBasis ι ℂ (OperatorL2 ν)) {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν))
    {A : OperatorL2 ν →L[ℂ] OperatorL2 μ} (hA : RepresentsKernel μ ν k A) (ij : ι × κ) :
    ⟪kernelProductBasis d e ij, hk.toLp k⟫_ℂ = ⟪d ij.2, A (e ij.1)⟫_ℂ := by
  change ⟪HilbertBasis.mkOfOrthogonalEqBot _ _ ij, hk.toLp k⟫_ℂ = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact productVector_coefficient _ _ hk hA

end SigmaModel.Bg.KernelProof
