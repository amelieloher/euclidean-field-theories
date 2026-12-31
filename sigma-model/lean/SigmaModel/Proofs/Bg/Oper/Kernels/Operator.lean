module

public import SigmaModel.Statements.Bg.Oper.HSTrace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# HSKernelOperator (L2779, L3231)

Construct the integral map using the square-integrable norm of its rows.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

namespace KernelProof

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

theorem norm_sq_L2 {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, ← lpNorm]
  have h := lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num) hf.aestronglyMeasurable
  rw [show ((2 : NNReal) : ENNReal) = 2 by norm_num,
    show ((2 : NNReal) : ℝ) = 2 by norm_num,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  simp only [Real.rpow_two] at h
  rw [h, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- The square-root of the integral of the squared row norm. -/
@[expose] noncomputable def rowNorm (ν : Measure Y) (k : X × Y → ℂ) (x : X) : ℝ :=
  √(∫ y, ‖k (x, y)‖ ^ 2 ∂ν)

omit [MeasurableSpace X] in
theorem rowNorm_nonneg (k : X × Y → ℂ) (x : X) : 0 ≤ rowNorm ν k x :=
  Real.sqrt_nonneg _

variable [SigmaFinite μ] [SigmaFinite ν]

theorem ae_row_memLp {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => k (x, y)) 2 ν := by
  have hi := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  filter_upwards [hi.prod_right_ae, hk.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hx

theorem rowNorm_sq_integral {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    Integrable (fun x => rowNorm ν k x ^ 2) μ ∧
      (∫ x, rowNorm ν k x ^ 2 ∂μ) = ∫ p, ‖k p‖ ^ 2 ∂μ.prod ν := by
  have hi := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  have h (x : X) : rowNorm ν k x ^ 2 = ∫ y, ‖k (x, y)‖ ^ 2 ∂ν :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [h]
  exact ⟨hi.integral_prod_left, (integral_prod _ hi).symm⟩

theorem rowNorm_memLp {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    MemLp (rowNorm ν k) 2 μ := by
  have h := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  have hm : AEStronglyMeasurable (rowNorm ν k) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable.integral_prod_right'
  exact (memLp_two_iff_integrable_sq hm).mpr (rowNorm_sq_integral hk).1

omit [SigmaFinite μ] in
theorem integral_mul_norm_le {E : Type*} [NormedAddCommGroup E] {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

private noncomputable def sectionIntegral (ν : Measure Y) (k : X × Y → ℂ)
    (f : OperatorL2 ν) (x : X) : ℂ :=
  ∫ y, k (x, y) * f y ∂ν

omit [MeasurableSpace X] [SigmaFinite ν] in
private theorem sectionIntegral_bound {k : X × Y → ℂ} {x : X}
    (hx : MemLp (fun y => k (x, y)) 2 ν) (f : OperatorL2 ν) :
    ‖sectionIntegral ν k f x‖ ≤ rowNorm ν k x * ‖f‖ := by
  unfold sectionIntegral rowNorm
  calc
    ‖∫ y, k (x, y) * f y ∂ν‖ ≤ ∫ y, ‖k (x, y) * f y‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ _ := by
      simp_rw [norm_mul]
      have h := integral_mul_norm_le hx (Lp.memLp f)
      rwa [← norm_sq_L2 (Lp.memLp f), Real.sqrt_sq (norm_nonneg _), Lp.toLp_coeFn] at h

private theorem sectionIntegral_memLp {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν))
    (f : OperatorL2 ν) :
    MemLp (sectionIntegral ν k f) 2 μ := by
  have hm := (hk.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  refine (rowNorm_memLp hk).of_le_mul (c := ‖f‖) hm ?_
  filter_upwards [ae_row_memLp hk] with x hx
  simpa only [Real.norm_of_nonneg (rowNorm_nonneg k x), mul_comm ‖f‖] using
    sectionIntegral_bound hx f

private noncomputable def kernelLinear {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    OperatorL2 ν →ₗ[ℂ] OperatorL2 μ where
  toFun f := (sectionIntegral_memLp hk f).toLp (sectionIntegral ν k f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (sectionIntegral_memLp hk (f + g)),
      MemLp.coeFn_toLp (sectionIntegral_memLp hk f),
      MemLp.coeFn_toLp (sectionIntegral_memLp hk g), ae_row_memLp hk,
      Lp.coeFn_add ((sectionIntegral_memLp hk f).toLp _) ((sectionIntegral_memLp hk g).toLp _)]
      with x hfg hf hg hx hadd
    rw [hfg, hadd]
    change sectionIntegral ν k (f + g) x = _ + _
    rw [hf, hg, sectionIntegral, sectionIntegral, sectionIntegral]
    refine Eq.trans (integral_congr_ae ?_) (integral_add
      (hx.integrable_mul (Lp.memLp f)) (hx.integrable_mul (Lp.memLp g)))
    filter_upwards [Lp.coeFn_add f g] with y hy
    change (f + g) y = f y + g y at hy
    simp only [hy, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (sectionIntegral_memLp hk (c • f)),
      MemLp.coeFn_toLp (sectionIntegral_memLp hk f),
      Lp.coeFn_smul c ((sectionIntegral_memLp hk f).toLp _)] with x hcf hf hsmul
    simp only [RingHom.id_apply, hcf, hsmul]
    change sectionIntegral ν k (c • f) x = c • _
    rw [hf, sectionIntegral, sectionIntegral, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    change (c • f) y = c • f y at hy
    rw [hy, smul_eq_mul, smul_eq_mul, mul_left_comm]

private noncomputable def kernelOperator {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    OperatorL2 ν →L[ℂ] OperatorL2 μ :=
  (kernelLinear hk).mkContinuous ‖(rowNorm_memLp hk).toLp (rowNorm ν k)‖ fun f => by
    rw [mul_comm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    change ∀ᵐ x ∂μ, ‖((sectionIntegral_memLp hk f).toLp _) x‖ ≤
      ‖f‖ * ‖((rowNorm_memLp hk).toLp _) x‖
    filter_upwards [MemLp.coeFn_toLp (sectionIntegral_memLp hk f),
      MemLp.coeFn_toLp (rowNorm_memLp hk), ae_row_memLp hk] with x hf hr hx
    simpa only [hf, hr, Real.norm_of_nonneg (rowNorm_nonneg k x), mul_comm ‖f‖] using
      sectionIntegral_bound hx f

private theorem kernelOperator_represents {k : X × Y → ℂ} (hk : MemLp k 2 (μ.prod ν)) :
    RepresentsKernel μ ν k (kernelOperator hk) := by
  intro f
  filter_upwards [MemLp.coeFn_toLp (sectionIntegral_memLp hk f), ae_row_memLp hk] with x hx hr
  exact ⟨hr.integrable_mul (Lp.memLp f), hx⟩

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem represents_unique {k : X × Y → ℂ} {A B : OperatorL2 ν →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ ν k A) (hB : RepresentsKernel μ ν k B) : A = B := by
  ext f : 1
  apply Lp.ext
  filter_upwards [hA f, hB f] with x hx hy using hx.2.trans hy.2.symm

end KernelProof

theorem HSKernelOperator.proof : HSKernelOperator.Stmt := by
  intro X Y _ _ μ ν _ _ k hk
  exact ⟨KernelProof.kernelOperator hk, KernelProof.kernelOperator_represents hk,
    fun _ h => KernelProof.represents_unique h (KernelProof.kernelOperator_represents hk)⟩

end SigmaModel.Bg
