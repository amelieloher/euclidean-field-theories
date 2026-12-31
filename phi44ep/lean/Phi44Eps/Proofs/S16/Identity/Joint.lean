module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Square integrable functions for the joint law

For Section 16.4 of `paper/phi44eps.tex`: the means `E_{R,h}[f(h_ρ,η)]` are iterated integrals over `h_ρ = k` with a law `μ` and over `η` with the laws `ν k`, that is, integrals for the law `μ ⊗ₘ ν` of the pair. Here
are the facts for a general Markov kernel `ν`: the iterated integrals (`tower`), three ways to see that a function of the pair is in `L²` (`memLp_fst`, `memLp_snd`, `memLp_joint`), and the inequality of Cauchy and Schwarz.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.TwoScale

/-- The inequality of Cauchy and Schwarz. -/
theorem abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := discrim_le_zero (a := ∫ x, f x ^ 2 ∂μ) (b := 2 * ∫ x, f x * g x ∂μ) (c := ∫ x, g x ^ 2 ∂μ) fun t => by
    have h₁ : Integrable (fun x => t * t * f x ^ 2) μ := hf.integrable_sq.const_mul _
    have h₂ : Integrable (fun x => 2 * t * (f x * g x)) μ := (hf.integrable_mul hg).const_mul _
    have h₄ : Integrable (fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) μ := h₁.add h₂
    have h₃ : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∫ x, (t * f x + g x) ^ 2 ∂μ = ∫ x, (t * t * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) ∂μ := integral_congr_ae (.of_forall fun x => by ring)
    rw [e, integral_add h₄ hg.integrable_sq, integral_add h₁ h₂, integral_const_mul, integral_const_mul] at h₃
    linarith only [h₃]
  rw [discrim] at h
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  exact Real.abs_le_sqrt (by linarith only [h])

/-- The product of two square integrable functions of independent variables. -/
theorem memLp_mul_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'} [SFinite μ] [SFinite μ'] {f : Ω → ℝ} {g : Ω' → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ') :
    MemLp (fun p : Ω × Ω' => f p.1 * g p.2) 2 (μ.prod μ') := by
  refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).2 ?_
  exact (hf.integrable_sq.mul_prod hg.integrable_sq).congr (.of_forall fun p => (mul_pow _ _ _).symm)

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} [IsProbabilityMeasure μ] {ν : Kernel E F} [IsMarkovKernel ν]

/-- The iterated integral of a function of the pair. -/
theorem tower {g : E × F → ℝ} (hg : Integrable g (μ ⊗ₘ ν)) :
    (∀ᵐ k ∂μ, Integrable (fun y => g (k, y)) (ν k)) ∧ Integrable (fun k => ∫ y, g (k, y) ∂ν k) μ ∧ ∫ k, ∫ y, g (k, y) ∂ν k ∂μ = ∫ p, g p ∂(μ ⊗ₘ ν) := by
  have h1 := hg
  rw [Measure.compProd] at h1
  refine ⟨((Measure.integrable_compProd_iff hg.aestronglyMeasurable).1 hg).1, ?_, (Measure.integral_compProd hg).symm⟩
  simpa using h1.integral_compProd

theorem memLp_fst {G : Type*} [NormedAddCommGroup G] {f : E → G} {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun q : E × F => f q.1) p (μ ⊗ₘ ν) :=
  hf.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd μ ν⟩

theorem memLp_snd {G : Type*} [NormedAddCommGroup G] {f : F → G} {p : ℝ≥0∞} (hf : MemLp f p (ν ∘ₘ μ)) : MemLp (fun q : E × F => f q.2) p (μ ⊗ₘ ν) :=
  hf.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd μ ν⟩

/-- A function of the pair is in `L²` if its second moments for the laws `ν k` have an integrable bound. -/
theorem memLp_joint {g : E × F → ℝ} (hg : Measurable g) {w : E → ℝ} (hw : Integrable w μ) (h : ∀ k, MemLp (fun y => g (k, y)) 2 (ν k)) (hle : ∀ k, ∫ y, g (k, y) ^ 2 ∂ν k ≤ w k) :
    MemLp g 2 (μ ⊗ₘ ν) := by
  refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 ((Measure.integrable_compProd_iff (hg.pow_const 2).aestronglyMeasurable).2 ⟨.of_forall fun k => (h k).integrable_sq, ?_⟩)
  have hm : StronglyMeasurable fun k => ∫ y, ‖g (k, y) ^ 2‖ ∂ν k := StronglyMeasurable.integral_kernel_prod_right' (f := fun p => ‖g p ^ 2‖) (hg.pow_const 2).norm.stronglyMeasurable
  refine hw.mono' hm.aestronglyMeasurable (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact hle k

end Phi44Eps.Proofs.TwoScale
