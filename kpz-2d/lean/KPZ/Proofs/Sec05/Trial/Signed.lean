module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Finite kernel representations of real trial coefficients

Finite positive and negative kernels implement the linear operations in Definition 5.14.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Trial

public theorem integrable_bounded {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hB x)

section

variable {E A B : Type*} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]

/-- A functional on bounded measurable tests given by two finite kernels. -/
@[expose] public def Represented (F : (E → ℝ) → A → ℝ) : Prop :=
  ∃ κ ν : Kernel A E, IsFiniteKernel κ ∧ IsFiniteKernel ν ∧
    ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → ∀ a,
      F f a = (∫ x, f x ∂κ a) - ∫ x, f x ∂ν a

public theorem Represented.ofKernel (κ : Kernel A E) [IsFiniteKernel κ] :
    Represented (fun f a => ∫ x, f x ∂κ a) := by
  refine ⟨κ, 0, inferInstance, inferInstance, fun f _ _ a => ?_⟩
  simp

public theorem Represented.zero : Represented (fun (_ : E → ℝ) (_ : A) => 0) := by
  refine ⟨0, 0, inferInstance, inferInstance, fun _ _ _ _ => ?_⟩
  simp

public theorem Represented.comap {F : (E → ℝ) → A → ℝ} (hF : Represented F)
    {g : B → A} (hg : Measurable g) : Represented (fun f b => F f (g b)) := by
  obtain ⟨κ, ν, hκ, hν, h⟩ := hF
  exact ⟨κ.comap g hg, ν.comap g hg, inferInstance, inferInstance, fun f hf hC b => h f hf hC (g b)⟩

public theorem Represented.add {F G : (E → ℝ) → A → ℝ} (hF : Represented F)
    (hG : Represented G) : Represented (fun f a => F f a + G f a) := by
  obtain ⟨κ, ν, hκ, hν, h⟩ := hF
  obtain ⟨κ', ν', hκ', hν', h'⟩ := hG
  refine ⟨κ + κ', ν + ν', inferInstance, inferInstance, fun f hf ⟨C, hC⟩ a => ?_⟩
  change F f a + G f a = (∫ x, f x ∂(κ a + κ' a)) - ∫ x, f x ∂(ν a + ν' a)
  rw [h f hf ⟨C,hC⟩, h' f hf ⟨C,hC⟩]
  rw [integral_add_measure (integrable_bounded hf hC) (integrable_bounded hf hC),
    integral_add_measure (integrable_bounded hf hC) (integrable_bounded hf hC)]
  ring

public theorem Represented.neg {F : (E → ℝ) → A → ℝ} (hF : Represented F) :
    Represented (fun f a => -F f a) := by
  obtain ⟨κ, ν, hκ, hν, h⟩ := hF
  exact ⟨ν, κ, hν, hκ, fun f hf hC a => by
    change -F f a = _
    rw [h f hf hC a, neg_sub]⟩

public theorem Represented.sub {F G : (E → ℝ) → A → ℝ} (hF : Represented F)
    (hG : Represented G) : Represented (fun f a => F f a - G f a) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

public theorem Represented.sum {ι : Type*} (S : Finset ι) {F : ι → (E → ℝ) → A → ℝ}
    (hF : ∀ i ∈ S, Represented (F i)) : Represented (fun f a => ∑ i ∈ S, F i f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Represented.zero (E := E) (A := A))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

public theorem Represented.integrate {F : (E → ℝ) → A → ℝ} (hF : Represented F)
    (κ : Kernel B A) [IsFiniteKernel κ] :
    Represented (fun f b => ∫ a, F f a ∂κ b) := by
  obtain ⟨ν, μ, hν, hμ, h⟩ := hF
  refine ⟨ν ∘ₖ κ, μ ∘ₖ κ, inferInstance, inferInstance, fun f hf ⟨C,hC⟩ b => ?_⟩
  have hn : Integrable f ((ν ∘ₖ κ) b) := integrable_bounded hf hC
  have hm : Integrable f ((μ ∘ₖ κ) b) := integrable_bounded hf hC
  simp_rw [h f hf ⟨C,hC⟩]
  rw [integral_sub hn.integral_comp hm.integral_comp, Kernel.integral_comp hn,
    Kernel.integral_comp hm]

private theorem weightedIntegral (κ : Kernel A E) [IsFiniteKernel κ] {w : A → ℝ}
    (hw : Measurable w) (a : A) (f : E → ℝ) :
    (∫ x, f x ∂Kernel.withDensity κ (fun a _ => ENNReal.ofReal (w a)) a) =
      max (w a) 0 * ∫ x, f x ∂κ a := by
  have hm : Measurable (Function.uncurry (fun a (_ : E) => ENNReal.ofReal (w a))) :=
    hw.ennreal_ofReal.comp measurable_fst
  rw [Kernel.withDensity_apply _ hm,
    integral_withDensity_eq_integral_toReal_smul measurable_const (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal']
  simp only [smul_eq_mul, integral_const_mul]

public theorem Represented.mul {F : (E → ℝ) → A → ℝ} (hF : Represented F)
    {w : A → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ a, |w a| ≤ C) :
    Represented (fun f a => w a * F f a) := by
  obtain ⟨κ, ν, hκ, hν, h⟩ := hF
  let scale (ρ : Kernel A E) [IsFiniteKernel ρ] (g : A → ℝ) :=
    Kernel.withDensity ρ (fun a _ => ENNReal.ofReal (g a))
  have hf₁ (ρ : Kernel A E) [IsFiniteKernel ρ] : IsFiniteKernel (scale ρ w) :=
    Kernel.isFiniteKernel_withDensity_of_bounded ρ ENNReal.ofReal_ne_top fun a _ =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC a))
  have hf₂ (ρ : Kernel A E) [IsFiniteKernel ρ] : IsFiniteKernel (scale ρ (-w)) :=
    Kernel.isFiniteKernel_withDensity_of_bounded ρ ENNReal.ofReal_ne_top fun a _ =>
      ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hC a))
  let p := scale κ w + scale ν (-w)
  let m := scale κ (-w) + scale ν w
  have : IsFiniteKernel (scale κ w) := hf₁ κ
  have : IsFiniteKernel (scale ν w) := hf₁ ν
  have : IsFiniteKernel (scale κ (-w)) := hf₂ κ
  have : IsFiniteKernel (scale ν (-w)) := hf₂ ν
  refine ⟨p, m, inferInstanceAs (IsFiniteKernel (scale κ w + scale ν (-w))),
    inferInstanceAs (IsFiniteKernel (scale κ (-w) + scale ν w)), fun f hf ⟨K,hK⟩ a => ?_⟩
  change w a * F f a = (∫ x, f x ∂(scale κ w a + scale ν (-w) a)) -
    ∫ x, f x ∂(scale κ (-w) a + scale ν w a)
  rw [h f hf ⟨K,hK⟩, integral_add_measure (integrable_bounded hf hK) (integrable_bounded hf hK),
    integral_add_measure (integrable_bounded hf hK) (integrable_bounded hf hK)]
  dsimp only [scale, Pi.neg_apply]
  have hw' : Measurable (fun a => -w a) := hw.neg
  rw [weightedIntegral κ hw a f, weightedIntegral ν hw a f,
    weightedIntegral κ hw' a f, weightedIntegral ν hw' a f]
  by_cases ha : 0 ≤ w a
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
    ring
  · rw [max_eq_right (le_of_not_ge ha), max_eq_left (neg_nonneg.mpr (le_of_not_ge ha))]
    ring

end
end KPZ.Trial
