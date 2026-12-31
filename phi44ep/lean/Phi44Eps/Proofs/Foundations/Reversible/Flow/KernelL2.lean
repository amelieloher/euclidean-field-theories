module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Phi44Eps.Proofs.Foundations.Reversible.Flow.EntropyCalculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The scalar `L²` realization of an invariant Markov kernel

Averaging over the kernel realizes the operator on `L²(μ)`.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal MeasureTheory

namespace Phi44Eps.Proofs.Reversible.Flow

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Iterated kernel integration for a function integrable under the image
measure. -/
theorem semigroupKernel_integral_comp (κ : Kernel α α) [IsSFiniteKernel κ] [SFinite μ]
    {f : α → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    (∫ y, f y ∂(κ ∘ₘ μ)) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

variable (κ : Kernel α α) [IsMarkovKernel κ] [IsProbabilityMeasure μ]
  (hκ : κ.Invariant μ)

include hκ in
private theorem semigroupKernelL2_sq_le {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, (∫ y, f y ∂κ x) ^ 2 ≤ ∫ y, f y ^ 2 ∂κ x := by
  have h₁ : Integrable f (κ ∘ₘ μ) := hκ.def.symm ▸ hf.integrable (by norm_num)
  have h₂ : Integrable (fun y => f y ^ 2) (κ ∘ₘ μ) := hκ.def.symm ▸ hf.integrable_sq
  filter_upwards [Measure.ae_integrable_of_integrable_comp h₁,
    Measure.ae_integrable_of_integrable_comp h₂] with x h₁x h₂x
  simpa only [div_one, integral_const, probReal_univ, one_smul, one_mul] using
    (semigroupWeightedCauchy (f := fun _ => 1) (g := f) (μ := κ x) (fun _ => zero_lt_one)
      (integrable_const _) h₁x (by simpa only [div_one] using h₂x) (by simp))

include hκ in
theorem semigroupKernelL2_mem {f : α → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 μ) :
    MemLp (fun x => ∫ y, f y ∂κ x) 2 μ := by
  have hI : Integrable (fun y => f y ^ 2) (κ ∘ₘ μ) := hκ.def.symm ▸ h₂.integrable_sq
  have hJ : Integrable (fun x => ∫ y, f y ^ 2 ∂κ x) μ := by
    have h := Measure.integrable_integral_norm_of_integrable_comp hI
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h
  have hm := hf.stronglyMeasurable.integral_kernel (κ := κ)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  exact hJ.mono' (hm.measurable.pow_const 2).aestronglyMeasurable (by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using semigroupKernelL2_sq_le κ hκ h₂)

omit [IsProbabilityMeasure μ] in
theorem semigroupL2_norm_sq (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  calc
    ‖f‖ ^ 2 = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _ |>.trans
        (by rw [Real.norm_eq_abs, sq_abs]))

include hκ

private theorem semigroupKernelL2_norm_toLp_le {f : α → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 μ) :
    ‖(semigroupKernelL2_mem κ hκ hf h₂).toLp (fun x => ∫ y, f y ∂κ x)‖ ≤ ‖h₂.toLp f‖ := by
  let F (x : α) := ∫ y, f y ∂κ x
  let G := (semigroupKernelL2_mem κ hκ hf h₂).toLp F
  have hG : ‖G‖ ^ 2 = ∫ x, F x ^ 2 ∂μ := by
    rw [semigroupL2_norm_sq]
    exact integral_congr_ae ((semigroupKernelL2_mem κ hκ hf h₂).coeFn_toLp.mono
      fun x h => congrArg (fun y : ℝ => y ^ 2) h)
  have hg : ‖h₂.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [semigroupL2_norm_sq]
    exact integral_congr_ae (h₂.coeFn_toLp.mono fun x h => congrArg (fun y : ℝ => y ^ 2) h)
  have hI : Integrable (fun y => f y ^ 2) (κ ∘ₘ μ) := hκ.def.symm ▸ h₂.integrable_sq
  have hJ : Integrable (fun x => ∫ y, f y ^ 2 ∂κ x) μ := by
    have h := Measure.integrable_integral_norm_of_integrable_comp hI
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h
  have he := semigroupKernel_integral_comp κ hI
  rw [hκ.def] at he
  have h := integral_mono_ae (semigroupKernelL2_mem κ hκ hf h₂).integrable_sq hJ
    (semigroupKernelL2_sq_le κ hκ h₂)
  rw [← he, ← hG, ← hg] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h

omit hκ

/-- Kernel averaging as a contraction on scalar (L^2) of an invariant
probability law. -/
@[expose] noncomputable def semigroupKernelL2 {ν : Measure α} (P : Kernel α α)
    [IsMarkovKernel P] [IsProbabilityMeasure ν] (hP : P.Invariant ν) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  let U (f : Lp ℝ 2 ν) := (semigroupKernelL2_mem P hP (Lp.stronglyMeasurable f).measurable
    (Lp.memLp f)).toLp (fun x => ∫ y, f y ∂P x)
  let A : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := U
      map_add' := by
        intro f g
        apply Lp.ext
        have hI (u : Lp ℝ 2 ν) : Integrable u (P ∘ₘ ν) :=
          hP.def.symm ▸ (Lp.memLp u).integrable (by norm_num)
        have hEq : ∀ᵐ x ∂ν, ∀ᵐ y ∂P x, (f + g) y = f y + g y :=
          Measure.ae_ae_of_ae_comp (by rw [hP.def]; exact Lp.coeFn_add f g)
        filter_upwards [(semigroupKernelL2_mem P hP (Lp.stronglyMeasurable (f + g)).measurable
          (Lp.memLp (f + g))).coeFn_toLp,
          (semigroupKernelL2_mem P hP (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp,
          (semigroupKernelL2_mem P hP (Lp.stronglyMeasurable g).measurable (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_add (U f) (U g), hEq, Measure.ae_integrable_of_integrable_comp (hI f),
          Measure.ae_integrable_of_integrable_comp (hI g)] with x hfg hf hg hsum he hIf hIg
        change U (f + g) x = (U f + U g) x
        rw [hsum, Pi.add_apply, show U (f + g) x = ∫ y, (f + g) y ∂P x from hfg,
          show U f x = ∫ y, f y ∂P x from hf, show U g x = ∫ y, g y ∂P x from hg,
          integral_congr_ae he, integral_add hIf hIg]
      map_smul' := by
        intro a f
        apply Lp.ext
        have he : ∀ᵐ x ∂ν, ∀ᵐ y ∂P x, (a • f) y = a • f y :=
          Measure.ae_ae_of_ae_comp (by rw [hP.def]; exact Lp.coeFn_smul a f)
        filter_upwards [(semigroupKernelL2_mem P hP (Lp.stronglyMeasurable (a • f)).measurable
          (Lp.memLp (a • f))).coeFn_toLp,
          (semigroupKernelL2_mem P hP (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp,
          Lp.coeFn_smul a (U f), he] with x haf hf hmul he
        change U (a • f) x = (a • U f) x
        rw [hmul, Pi.smul_apply, show U (a • f) x = ∫ y, (a • f) y ∂P x from haf,
          show U f x = ∫ y, f y ∂P x from hf, integral_congr_ae he, integral_smul] }
  A.mkContinuous 1 (fun f => by
    change ‖U f‖ ≤ 1 * ‖f‖
    simpa only [one_mul, Lp.toLp_coeFn] using
      semigroupKernelL2_norm_toLp_le P hP (Lp.stronglyMeasurable f).measurable (Lp.memLp f))

include hκ

theorem semigroupKernelL2_ae (f : Lp ℝ 2 μ) :
    (semigroupKernelL2 κ hκ f : α → ℝ) =ᵐ[μ] fun x => ∫ y, f y ∂κ x :=
  (semigroupKernelL2_mem κ hκ (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp

end Phi44Eps.Proofs.Reversible.Flow
