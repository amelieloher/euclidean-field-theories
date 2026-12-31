module

public import KPZ.Proofs.Sec06.Futures.Variation
public import KPZ.Proofs.Sec05.Trial.Signed
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Composition and products of finite signed kernels as used for
the future blocks in the proof of Lemma 6.7. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Futures

open KPZ.Trial

section Signed

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

public theorem signedIntegrable_toMeasure (μ : Measure A) [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    μ.toSignedMeasure.Integrable f := by
  rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  exact Trial.integrable_bounded hf hM

public theorem integrateSigned_difference (μ ρ : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    {f : A → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    integrateSigned (μ.toSignedMeasure - ρ.toSignedMeasure) f =
      (∫ x, f x ∂μ) - ∫ x, f x ∂ρ := by
  unfold integrateSigned
  rw [VectorMeasure.integral_sub_vectorMeasure (signedIntegrable_toMeasure μ hf hM)
    (signedIntegrable_toMeasure ρ hf hM)]
  change integrateSigned μ.toSignedMeasure f - integrateSigned ρ.toSignedMeasure f = _
  rw [integrateSigned_toMeasure, integrateSigned_toMeasure]

private theorem integral_measureComp (κ : Kernel A B) [IsFiniteKernel κ]
    (μ : Measure A) [IsFiniteMeasure μ] {f : B → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂κ ∘ₘ μ) = ∫ a, ∫ x, f x ∂κ a ∂μ := by
  have hb : Integrable f (κ ∘ₘ μ) := Trial.integrable_bounded hf hM
  rw [Measure.comp_eq_comp_const_apply] at hb ⊢
  rw [Kernel.integral_comp hb, Kernel.const_apply]

public theorem represented_measurable {F : (B → ℝ) → A → ℝ} (hF : Represented F)
    {f : B → ℝ} (hf : Measurable f) (hb : ∃ M, ∀ x, |f x| ≤ M) : Measurable (F f) := by
  obtain ⟨κ, ρ, _, _, h⟩ := hF
  rw [funext (h f hf hb)]
  exact (hf.stronglyMeasurable.integral_kernel).measurable.sub
    (hf.stronglyMeasurable.integral_kernel).measurable

private theorem abs_integral_kernel (κ : Kernel A B) [IsFiniteKernel κ]
    {f : B → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (a : A) :
    |∫ x, f x ∂κ a| ≤ |M| * (κ.bound : ℝ≥0∞).toReal := by
  calc
    _ ≤ |M| * (κ a).real univ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (μ := κ a)
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le ((hM x).trans (le_abs_self _)))
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono κ.bound_ne_top (κ.measure_le_bound a _)) (abs_nonneg _)

public theorem represented_bounded {F : (B → ℝ) → A → ℝ} (hF : Represented F)
    {f : B → ℝ} (hf : Measurable f) (hb : ∃ M, ∀ x, |f x| ≤ M) :
    ∃ M, ∀ a, |F f a| ≤ M := by
  obtain ⟨κ, ρ, _, _, h⟩ := hF
  obtain ⟨M, hM⟩ := hb
  refine ⟨|M| * (κ.bound : ℝ≥0∞).toReal + |M| * (ρ.bound : ℝ≥0∞).toReal, fun a => ?_⟩
  rw [h f hf ⟨M, hM⟩ a]
  exact (abs_sub _ _).trans
    (add_le_add (abs_integral_kernel κ hM a) (abs_integral_kernel ρ hM a))

/-- A finite signed kernel induces a linear map on finite signed measures. -/
public theorem represented_linearMap {F : (B → ℝ) → A → ℝ} (hF : Represented F) :
    ∃ L : SignedMeasure A →ₗ[ℝ] SignedMeasure B,
      ∀ ν (f : B → ℝ), Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
        integrateSigned (L ν) f = integrateSigned ν (F f) := by
  have hrep := hF
  obtain ⟨κ, ρ, hκ, hρ, h⟩ := hrep
  let L (ν : SignedMeasure A) : SignedMeasure B :=
    ((κ ∘ₘ ν.toJordanDecomposition.posPart).toSignedMeasure -
      (ρ ∘ₘ ν.toJordanDecomposition.posPart).toSignedMeasure) -
    ((κ ∘ₘ ν.toJordanDecomposition.negPart).toSignedMeasure -
      (ρ ∘ₘ ν.toJordanDecomposition.negPart).toSignedMeasure)
  have he (ν : SignedMeasure A) {f : B → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
      integrateSigned (L ν) f = integrateSigned ν (F f) := by
    have hg := represented_measurable hF hf ⟨M,hM⟩
    obtain ⟨D,hD⟩ := represented_bounded hF hf ⟨M,hM⟩
    let p := ν.toJordanDecomposition.posPart
    let m := ν.toJordanDecomposition.negPart
    have hν : ν = p.toSignedMeasure - m.toSignedMeasure :=
      ν.toSignedMeasure_toJordanDecomposition.symm
    conv_rhs => rw [hν, integrateSigned_difference p m hg hD]
    have hi (μ : Measure A) [IsFiniteMeasure μ] (k : Kernel A B) [IsFiniteKernel k] :
        (k ∘ₘ μ).toSignedMeasure.Integrable f :=
      signedIntegrable_toMeasure _ hf hM
    unfold L integrateSigned
    rw [VectorMeasure.integral_sub_vectorMeasure
      ((hi p κ).sub_vectorMeasure (hi p ρ)) ((hi m κ).sub_vectorMeasure (hi m ρ))]
    change integrateSigned ((κ ∘ₘ p).toSignedMeasure - (ρ ∘ₘ p).toSignedMeasure) f -
      integrateSigned ((κ ∘ₘ m).toSignedMeasure - (ρ ∘ₘ m).toSignedMeasure) f = _
    rw [integrateSigned_difference _ _ hf hM, integrateSigned_difference _ _ hf hM]
    simp_rw [integral_measureComp _ _ hf hM, h f hf ⟨M,hM⟩,
      integral_sub (Trial.integrable_bounded
        (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable
        (abs_integral_kernel κ hM)) (Trial.integrable_bounded
        (hf.stronglyMeasurable.integral_kernel (κ := ρ)).measurable
        (abs_integral_kernel ρ hM))]
  let lin : SignedMeasure A →ₗ[ℝ] SignedMeasure B :=
    { toFun := L
      map_add' := fun ν σ => signedIntegrals_ext _ _ fun f hf hb => by
        obtain ⟨D,hD⟩ := represented_bounded hF hf ⟨1,hb⟩
        have hg := represented_measurable hF hf ⟨1,hb⟩
        rw [he _ hf hb]
        unfold integrateSigned
        rw [VectorMeasure.integral_add_vectorMeasure (signedIntegrable_bounded ν hg hD)
          (signedIntegrable_bounded σ hg hD),
          VectorMeasure.integral_add_vectorMeasure (signedIntegrable_bounded _ hf hb)
            (signedIntegrable_bounded _ hf hb)]
        change integrateSigned ν (F f) + integrateSigned σ (F f) =
          integrateSigned (L ν) f + integrateSigned (L σ) f
        rw [he _ hf hb, he _ hf hb]
      map_smul' := fun c ν => signedIntegrals_ext _ _ fun f hf hb => by
        change integrateSigned (L (c • ν)) f = integrateSigned (c • L ν) f
        rw [he _ hf hb]
        unfold integrateSigned
        rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_smul_vectorMeasure]
        exact congrArg (c • ·) (he _ hf hb).symm }
  exact ⟨lin, fun ν f hf ⟨_,hb⟩ => he ν hf hb⟩

public theorem represented_map {F : (B → ℝ) → A → ℝ} (hF : Represented F)
    {g : B → C} (hg : Measurable g) :
    Represented (fun f a => F (f ∘ g) a) := by
  obtain ⟨κ, ρ, _, _, h⟩ := hF
  refine ⟨κ.map g, ρ.map g, inferInstance, inferInstance, ?_⟩
  intro f hf ⟨M, hb⟩ a
  change F (f ∘ g) a = _
  rw [h _ (hf.comp hg) ⟨M, fun b => hb (g b)⟩ a, Kernel.map_apply _ hg,
    Kernel.map_apply _ hg, integral_map hg.aemeasurable hf.aestronglyMeasurable,
    integral_map hg.aemeasurable hf.aestronglyMeasurable]
  rfl

end Signed
end KPZ.Futures

namespace KPZ.Futures

open KPZ.Trial

section Product

variable {A B C I : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace I]

public theorem represented_slice_measurable {F : (C → ℝ) → A → ℝ} (hF : Represented F)
    {f : B × C → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) (a : A) :
    Measurable (fun b => F (fun c => f (b,c)) a) := by
  obtain ⟨κ,ρ,_,_,he⟩ := hF
  have hh (b : B) : F (fun c => f (b,c)) a =
      (∫ c, f (b,c) ∂κ a) - ∫ c, f (b,c) ∂ρ a :=
    he _ (hf.comp (measurable_const.prodMk measurable_id)) ⟨M, fun c => hM (b,c)⟩ _
  simp_rw [hh]
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := κ a)).measurable.sub
    (hf.stronglyMeasurable.integral_prod_right' (ν := ρ a)).measurable

omit [MeasurableSpace B] in
private theorem abs_integral_row {f : B × C → ℝ}
    {M : ℝ} (hM : ∀ z, |f z| ≤ M) (μ : Measure C) [IsFiniteMeasure μ] (b : B) :
    |∫ c, f (b,c) ∂μ| ≤ |M| * μ.real univ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all _ fun c => (Real.norm_eq_abs _).trans_le ((hM (b,c)).trans (le_abs_self _)))

public theorem represented_prod {F : (B → ℝ) → A → ℝ} (hF : Represented F)
    {G : (C → ℝ) → A → ℝ} (hG : Represented G) :
    Represented (fun f a => F (fun b => G (fun c => f (b,c)) a) a) := by
  have hcopy := hG
  obtain ⟨κ,ρ,_,_,he⟩ := hF
  obtain ⟨ν,σ,_,_,hg⟩ := hcopy
  refine ⟨κ ×ₖ ν + ρ ×ₖ σ, κ ×ₖ σ + ρ ×ₖ ν, inferInstance, inferInstance,
    fun f hf ⟨M,hM⟩ a => ?_⟩
  let g (b : B) := G (fun c => f (b,c)) a
  have hgm : Measurable g := represented_slice_measurable hG hf hM a
  have hgf (b : B) : g b = (∫ c, f (b,c) ∂ν a) - (∫ c, f (b,c) ∂σ a) :=
    hg _ (hf.comp (measurable_const.prodMk measurable_id)) ⟨M, fun c => hM (b,c)⟩ a
  have hgb (b : B) : |g b| ≤ |M| * (ν a).real univ + |M| * (σ a).real univ := by
    rw [hgf]
    exact (abs_sub _ _).trans (add_le_add (abs_integral_row hM (ν a) b)
      (abs_integral_row hM (σ a) b))
  have hp (μ : Measure B) [IsFiniteMeasure μ] (ψ : Measure C) [IsFiniteMeasure ψ] :
      Integrable (fun b => ∫ c, f (b,c) ∂ψ) μ :=
    Trial.integrable_bounded hf.stronglyMeasurable.integral_prod_right'.measurable
      (abs_integral_row hM ψ)
  change F g a = (∫ z, f z ∂((κ ×ₖ ν + ρ ×ₖ σ) a)) -
    ∫ z, f z ∂((κ ×ₖ σ + ρ ×ₖ ν) a)
  rw [he g hgm ⟨_,hgb⟩ a]
  simp_rw [hgf, integral_sub (hp _ _) (hp _ _)]
  simp only [add_apply, Kernel.prod_apply]
  rw [integral_add_measure (Trial.integrable_bounded hf hM) (Trial.integrable_bounded hf hM),
    integral_add_measure (Trial.integrable_bounded hf hM) (Trial.integrable_bounded hf hM)]
  simp_rw [integral_prod f (Trial.integrable_bounded hf hM)]
  ring

public theorem represented_smul_test {F : (B → ℝ) → A → ℝ} (hF : Represented F)
    (v : ℝ) {f : B → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (a : A) :
    F (fun x => v * f x) a = v * F f a := by
  obtain ⟨κ,ρ,_,_,he⟩ := hF
  rw [he (fun x => v * f x) (measurable_const.mul hf) ⟨|v| * M, fun x => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)⟩,
    he _ hf ⟨M,hM⟩, integral_const_mul, integral_const_mul, mul_sub]

public theorem represented_sub_test {F : (B → ℝ) → A → ℝ} (hF : Represented F)
    {f g : B → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ x, |f x| ≤ M) (hN : ∀ x, |g x| ≤ N) (a : A) :
    F (fun x => f x - g x) a = F f a - F g a := by
  obtain ⟨κ,ρ,_,_,he⟩ := hF
  rw [he (fun x => f x - g x) (hf.sub hg) ⟨M+N, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩,
    he _ hf ⟨M,hM⟩, he _ hg ⟨N,hN⟩,
    integral_sub (Trial.integrable_bounded hf hM) (Trial.integrable_bounded hg hN),
    integral_sub (Trial.integrable_bounded hf hM) (Trial.integrable_bounded hg hN)]
  ring

public theorem represented_eval {g : A → B} (hg : Measurable g) :
    Represented (fun f a => f (g a)) := by
  refine ⟨(Kernel.id (α := B)).comap g hg, 0, inferInstance, inferInstance, ?_⟩
  intro f hf _ a
  rw [Kernel.comap_apply, Kernel.id_apply, integral_dirac' f _ hf.stronglyMeasurable]
  simp

end Product
end KPZ.Futures
