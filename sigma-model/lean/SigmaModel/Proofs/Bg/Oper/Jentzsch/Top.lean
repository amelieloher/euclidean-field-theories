module

public import SigmaModel.Statements.Bg.Oper.Jentzsch
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Jentzsch

A continuous strictly positive kernel has a simple positive top mode
(L275–L278, L2779, L6560, L6570, L7282, L7820).
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg
namespace Jentzsch

private theorem exists_unit_top_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E)
    (hA : 0 < ‖A‖) (hc : IsCompactOperator A) (hp : A.IsPositive) :
    ∃ v : E, ‖v‖ = 1 ∧ A v = (‖A‖ : ℂ) • v := by
  have : Nontrivial (E →L[ℂ] E) := ⟨⟨A, 0, norm_pos_iff.mp hA⟩⟩
  have hr : (‖A‖ : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hs : (‖A‖ : ℂ) ∈ spectrum ℂ A :=
    spectrum.algebraMap_mem ℂ
      (CStarAlgebra.norm_mem_spectrum_of_nonneg A
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp))
  obtain ⟨u, hu⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hr).2 hs).exists_hasEigenvector
  obtain ⟨hu, hu0⟩ := Module.End.hasEigenvector_iff.mp hu
  have heu : A u = (‖A‖ : ℂ) • u := Module.End.mem_eigenspace_iff.mp hu
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le),
      inv_mul_cancel₀ hnu.ne']
  · rw [map_smul, heu, smul_comm]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem lp_integrable (f : OperatorL2 μ) : Integrable (f : X → ℂ) μ :=
  (Lp.memLp f).integrable (by norm_num)

private theorem integral_norm_pos {f : OperatorL2 μ} (hf : f ≠ 0) :
    0 < ∫ x, ‖f x‖ ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) (Ne.symm ?_)
  intro hz
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all μ fun x => norm_nonneg (f x)) (lp_integrable f).norm).1 hz
  apply hf
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_zero ℂ 2 μ] with x hx hzero
  exact (norm_eq_zero.mp hx).trans hzero.symm

omit [IsFiniteMeasure μ] in
private theorem integral_sq_norm (f : OperatorL2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [L2.inner_def, ← integral_re (L2.integrable_inner f f)] at h
  simpa only [inner_self_eq_norm_sq] using h

omit [IsFiniteMeasure μ] in
private theorem ae_eq_norm_of_le_of_norm_le (f g : OperatorL2 μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) (hn : ‖g‖ ≤ ‖f‖) :
    ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖ := by
  have hf := (Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hg := (Lp.memLp g).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ ‖g x‖ ^ 2 - ‖f x‖ ^ 2 :=
    hfg.mono fun x hx => sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hzero : (∫ x, (‖g x‖ ^ 2 - ‖f x‖ ^ 2) ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnonneg)
    rw [integral_sub hg hf, integral_sq_norm g, integral_sq_norm f, sub_nonpos]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg (hg.sub hf)).1 hzero]
    with x hx
  change ‖g x‖ ^ 2 - ‖f x‖ ^ 2 = 0 at hx
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    (sub_eq_zero.mp hx).symm

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]
  {k : X × X → ℝ} {A : OperatorL2 μ →L[ℂ] OperatorL2 μ}

omit [IsFiniteMeasure μ] in
private theorem kernel_integrable (hk : Continuous k)
    {f : X → ℂ} (hf : Integrable f μ) (x : X) :
    Integrable (fun y => (k (x, y) : ℂ) * f y) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  exact hf.bdd_mul
    ((Complex.continuous_ofReal.comp (hk.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (ae_of_all μ fun y => by simpa only [Complex.norm_real] using hC (x, y) (by simp))

omit [IsFiniteMeasure μ] in
private theorem real_kernel_integrable (hk : Continuous k) {f : X → ℝ}
    (hf : Integrable f μ) (x : X) : Integrable (fun y => k (x, y) * f y) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  exact hf.bdd_mul
    (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all μ fun y => hC (x, y) (by simp))

omit [IsFiniteMeasure μ] in
private theorem continuous_kernel_integral (hk : Continuous k) {f : X → ℝ}
    (hf : Integrable f μ) : Continuous (fun x => ∫ y, k (x, y) * f y ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun y => C * ‖f y‖)
  · exact Eventually.of_forall fun z => (real_kernel_integrable hk hf z).aestronglyMeasurable
  · exact Eventually.of_forall fun z => ae_of_all μ fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (z, y) (by simp)) (norm_nonneg _)
  · exact hf.norm.const_mul C
  · exact ae_of_all μ fun y =>
      ((hk.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt

omit [IsFiniteMeasure μ] [BorelSpace X] in
private theorem kernel_lower_bound (hμ : μ ≠ 0) (hk : Continuous k)
    (hpos : ∀ p, 0 < k p) : ∃ δ : ℝ, 0 < δ ∧ ∀ p, δ ≤ k p := by
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x⟩ := Measure.nonempty_of_neZero μ
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn
    ⟨(x, x), Set.mem_univ _⟩ hk.continuousOn
  exact ⟨k p, hpos p, fun q => hp (Set.mem_univ q)⟩

omit [IsFiniteMeasure μ] [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem image_of_real (hrep : RepresentsKernel μ μ (fun p => k p) A)
    {w : OperatorL2 μ} {g : X → ℝ} (hw : w =ᵐ[μ] fun x => (g x : ℂ)) :
    A w =ᵐ[μ] fun x => ((∫ y, k (x, y) * g y ∂μ : ℝ) : ℂ) := by
  filter_upwards [hrep w] with x hx
  rw [hx.2, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hw] with y hy
  rw [hy, Complex.ofReal_mul]

private theorem kernel_norm_integral_pos (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ p, δ ≤ k p) {f : OperatorL2 μ} (hf : f ≠ 0) (x : X) :
    0 < ∫ y, k (x, y) * ‖f y‖ ∂μ := by
  have hi := (lp_integrable f).norm
  calc
    0 < δ * ∫ y, ‖f y‖ ∂μ := mul_pos hδ (integral_norm_pos hf)
    _ = ∫ y, δ * ‖f y‖ ∂μ := (integral_const_mul δ _).symm
    _ ≤ ∫ y, k (x, y) * ‖f y‖ ∂μ :=
      integral_mono (hi.const_mul δ) (real_kernel_integrable hk hi x)
        (fun y => mul_le_mul_of_nonneg_right (hmin (x, y)) (norm_nonneg _))

private theorem kernel_operator_nonzero (hμ : μ ≠ 0) (hk : Continuous k)
    {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ p, δ ≤ k p)
    (hrep : RepresentsKernel μ μ (fun p => k p) A) : A ≠ 0 := by
  have hmem : MemLp (fun _ : X => (1 : ℂ)) 2 μ := memLp_const _
  let w := hmem.toLp _
  have hw : w =ᵐ[μ] fun _ => (1 : ℂ) := hmem.coeFn_toLp
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  have hw0 : w ≠ 0 := by
    intro he
    have h := hw.symm.trans (he ▸ Lp.coeFn_zero ℂ 2 μ)
    obtain ⟨x, hx⟩ := h.exists
    exact one_ne_zero (show (1 : ℂ) = 0 from hx)
  have hreal : w =ᵐ[μ] fun x => (↑‖w x‖ : ℂ) :=
    hw.mono fun x hx => by simp [hx]
  intro he
  have ha : A w =ᵐ[μ] 0 := by
    rw [he, zero_apply]
    exact Lp.coeFn_zero ℂ 2 μ
  obtain ⟨x, hx⟩ := ((image_of_real hrep hreal).symm.trans ha).exists
  exact (kernel_norm_integral_pos hk hδ hmin hw0 x).ne'
    (Complex.ofReal_eq_zero.mp (show ((∫ y, k (x, y) * ‖w y‖ ∂μ : ℝ) : ℂ) = 0 from hx))

omit [IsFiniteMeasure μ] [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem exists_lp_abs (f : OperatorL2 μ) :
    ∃ w : OperatorL2 μ, (w =ᵐ[μ] fun x => (↑‖f x‖ : ℂ)) ∧ ‖w‖ = ‖f‖ := by
  have hm : MemLp (fun x => (↑‖f x‖ : ℂ)) 2 μ := (Lp.memLp f).norm.ofReal
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def f]
  congr 1
  exact eLpNorm_congr_norm_ae hm.aestronglyMeasurable (Lp.aestronglyMeasurable f)
    (ae_of_all μ fun x => by simp)

omit [IsFiniteMeasure μ] [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem top_saturates_kernel_bound
    (hpos : ∀ p, 0 < k p) (hrep : RepresentsKernel μ μ (fun p => k p) A)
    (f : OperatorL2 μ) (hf : A f = (‖A‖ : ℂ) • f) :
    ∀ᵐ x ∂μ, ‖A‖ * ‖f x‖ = ∫ y, k (x, y) * ‖f y‖ ∂μ := by
  obtain ⟨w, hw, hwn⟩ := exists_lp_abs f
  have hAw : ∀ᵐ x ∂μ, ‖A w x‖ = ∫ y, k (x, y) * ‖f y‖ ∂μ := by
    filter_upwards [image_of_real hrep hw] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg]
    exact integral_nonneg fun y => mul_nonneg (hpos _).le (norm_nonneg _)
  have hle : ∀ᵐ x ∂μ, ‖A f x‖ ≤ ‖A w x‖ := by
    filter_upwards [hrep f, hAw] with x hx hwx
    rw [hx.2, hwx]
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos _).le] using
      (norm_integral_le_integral_norm (fun y => (k (x, y) : ℂ) * f y) (μ := μ))
  have hn : ‖A w‖ ≤ ‖A f‖ := calc
    ‖A w‖ ≤ ‖A‖ * ‖w‖ := A.le_opNorm w
    _ = ‖A f‖ := by
      rw [hwn, hf, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have heq := ae_eq_norm_of_le_of_norm_le (A f) (A w) hle hn
  rw [hf] at heq
  filter_upwards [heq, Lp.coeFn_smul (‖A‖ : ℂ) f, hAw] with x hx hs hwx
  change ((‖A‖ : ℂ) • f) x = (‖A‖ : ℂ) * f x at hs
  rw [← hwx, ← hx, hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private theorem positive_top_eigenvector
    (hk : Continuous k) (hpos : ∀ p, 0 < k p) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ p, δ ≤ k p) (hrep : RepresentsKernel μ μ (fun p => k p) A)
    (hA : 0 < ‖A‖) (f : OperatorL2 μ) (hfn : ‖f‖ = 1) (hf : A f = (‖A‖ : ℂ) • f) :
    ∃ (ψ : C(X, ℝ)) (w : OperatorL2 μ), (∀ x, 0 < ψ x) ∧
      (w =ᵐ[μ] fun x => (ψ x : ℂ)) ∧ ‖w‖ = 1 ∧ A w = (‖A‖ : ℂ) • w := by
  obtain ⟨w, hw, hwn⟩ := exists_lp_abs f
  let ψ : C(X, ℝ) :=
    ⟨fun x => (∫ y, k (x, y) * ‖f y‖ ∂μ) / ‖A‖,
      (continuous_kernel_integral hk (lp_integrable f).norm).div_const _⟩
  have hsat := top_saturates_kernel_bound hpos hrep f hf
  have hf0 : f ≠ 0 := by
    intro he
    simp [he] at hfn
  refine ⟨ψ, w, fun x => div_pos (kernel_norm_integral_pos hk hδ hmin hf0 x) hA,
    ?_, hwn.trans hfn, ?_⟩
  · filter_upwards [hsat, hw] with x hx hwx
    rw [hwx]
    congr 1
    exact (eq_div_iff hA.ne').2 (by rw [mul_comm, hx])
  · apply Lp.ext
    filter_upwards [image_of_real hrep hw, Lp.coeFn_smul (‖A‖ : ℂ) w, hsat, hw]
      with x hAx hs hx hwx
    change ((‖A‖ : ℂ) • w) x = (‖A‖ : ℂ) * w x at hs
    rw [hAx, hs, hwx, ← Complex.ofReal_mul, hx]

private theorem strict_kernel_bound_of_zero_mean
    (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ p, δ ≤ k p)
    {f : OperatorL2 μ} (hf : f ≠ 0) (hm : ∫ y, f y ∂μ = 0) (x : X) :
    ‖∫ y, (k (x, y) : ℂ) * f y ∂μ‖ < ∫ y, k (x, y) * ‖f y‖ ∂μ := by
  have hi := lp_integrable f
  have hshift : (∫ y, ((k (x, y) - δ : ℝ) : ℂ) * f y ∂μ) =
      ∫ y, (k (x, y) : ℂ) * f y ∂μ := by
    simp_rw [Complex.ofReal_sub, sub_mul]
    rw [integral_sub (kernel_integrable hk hi x) (hi.const_mul (δ : ℂ)), integral_const_mul,
      hm, mul_zero, sub_zero]
  have hδpos : 0 < δ * ∫ y, ‖f y‖ ∂μ := mul_pos hδ (integral_norm_pos hf)
  rw [← hshift]
  calc
    _ ≤ ∫ y, (k (x, y) - δ) * ‖f y‖ ∂μ := by
      simpa only [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (hmin _))] using
        (norm_integral_le_integral_norm (fun y => ((k (x, y) - δ : ℝ) : ℂ) * f y) (μ := μ))
    _ = (∫ y, k (x, y) * ‖f y‖ ∂μ) - δ * ∫ y, ‖f y‖ ∂μ := by
      simp_rw [sub_mul]
      rw [integral_sub (real_kernel_integrable hk hi.norm x) (hi.norm.const_mul δ),
        integral_const_mul]
    _ < _ := sub_lt_self _ hδpos

private theorem top_eq_zero_of_zero_mean
    (hμ : μ ≠ 0) (hk : Continuous k) (hpos : ∀ p, 0 < k p)
    {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ p, δ ≤ k p)
    (hrep : RepresentsKernel μ μ (fun p => k p) A)
    (f : OperatorL2 μ) (hf : A f = (‖A‖ : ℂ) • f) (hm : ∫ y, f y ∂μ = 0) : f = 0 := by
  by_contra hf0
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  have h : ∀ᵐ x ∂μ, ‖A‖ * ‖f x‖ < ‖A‖ * ‖f x‖ := by
    filter_upwards [hrep f, top_saturates_kernel_bound hpos hrep f hf,
      Lp.coeFn_smul (‖A‖ : ℂ) f] with x hr hs hsmul
    have hb := strict_kernel_bound_of_zero_mean hk hδ hmin hf0 hm x
    change ((‖A‖ : ℂ) • f) x = (‖A‖ : ℂ) * f x at hsmul
    rw [← hr.2, ← hs, hf, hsmul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb
  obtain ⟨x, hx⟩ := h.exists
  exact (lt_irrefl _) hx

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem top_simple (A : OperatorL2 μ →L[ℂ] OperatorL2 μ)
    (v : OperatorL2 μ) (hv : A v = (‖A‖ : ℂ) • v) (hmv : ∫ x, v x ∂μ ≠ 0)
    (hzero : ∀ g : OperatorL2 μ,
      A g = (‖A‖ : ℂ) • g → (∫ x, g x ∂μ = 0) → g = 0)
    (f : OperatorL2 μ) (hf : A f = (‖A‖ : ℂ) • f) : ∃ c : ℂ, f = c • v := by
  let c := (∫ x, f x ∂μ) / (∫ x, v x ∂μ)
  refine ⟨c, sub_eq_zero.mp (hzero (f - c • v) ?_ ?_)⟩
  · rw [map_sub, map_smul, hf, hv, smul_sub, smul_comm c]
  · calc
      (∫ x, (f - c • v) x ∂μ) = ∫ x, f x - c * v x ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub f (c • v), Lp.coeFn_smul c v] with x hs hc
        change (f - c • v) x = f x - (c • v) x at hs
        change (c • v) x = c * v x at hc
        rw [hs, hc]
      _ = 0 := by
        rw [integral_sub (lp_integrable f) ((lp_integrable v).const_mul c), integral_const_mul,
          div_mul_cancel₀ _ hmv, sub_self]

end Jentzsch

open Jentzsch in
theorem Jentzsch.proof : Jentzsch.Stmt := by
  intro X _ _ _ _ μ _ hμ k hk hpos A hc hp hrep
  obtain ⟨δ, hδ, hmin⟩ := kernel_lower_bound hμ hk hpos
  have hA := norm_pos_iff.mpr (kernel_operator_nonzero hμ hk hδ hmin hrep)
  obtain ⟨f, hfn, hf⟩ := exists_unit_top_eigenvector A hA hc hp
  obtain ⟨ψ, w, hψ, hw, hwn, hAw⟩ := positive_top_eigenvector hk hpos hδ hmin hrep hA f hfn hf
  have hw0 : w ≠ 0 := by
    intro he
    simp [he] at hwn
  have hmagnitude : (fun x => (↑‖w x‖ : ℂ)) =ᵐ[μ] w := by
    filter_upwards [hw] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (hψ x).le]
  have hmw : ∫ x, w x ∂μ ≠ 0 := by
    rw [← integral_congr_ae hmagnitude, integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr (integral_norm_pos hw0).ne'
  exact ⟨hA, ψ, w, hψ, hw, hwn, hAw,
    top_simple A w hAw hmw (top_eq_zero_of_zero_mean hμ hk hpos hδ hmin hrep)⟩

end SigmaModel.Bg
