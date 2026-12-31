module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernels that are mixtures of products

Let `k(φ,ψ) = ∫ W(φ,z) W(ψ,z) γ(dz)` with `W ≥ 0`. By Fubini the form `∬ F(φ) G(ψ) k(φ,ψ)` is `∫ f(z) g(z) γ(dz)`, with `f(z) = ∫ F(φ) W(φ,z) μ(dφ)` and `g` alike. So it is nonnegative
for `F = G`, and it satisfies the Schwarz inequality. This is the abstract step of the arguments cited in `paper/phi44eps.tex`, lines 1071 and 1095.
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.ReflectedCoupling

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {γ : Measure Z} {W : X → Z → ℝ} {k : X → X → ℝ}

/-- Fubini for a mixture: the form of the kernel is the integral of the product of the two transforms. -/
theorem integrable_and_integral_eq [SFinite γ] (hW : Measurable (Function.uncurry W)) (hW0 : ∀ x z, 0 ≤ W x z)
    (hi : ∀ x y, Integrable (fun z => W x z * W y z) γ) (hk : ∀ x y, ∫ z, W x z * W y z ∂γ = k x y) {μ ν : Measure X} [SFinite μ] [SFinite ν] {F G : X → ℝ}
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G ν) (hFG : Integrable (fun p : X × X => F p.1 * G p.2 * k p.1 p.2) (μ.prod ν)) :
    Integrable (fun z => (∫ x, F x * W x z ∂μ) * ∫ y, G y * W y z ∂ν) γ ∧
      ∫ p : X × X, F p.1 * G p.2 * k p.1 p.2 ∂μ.prod ν = ∫ z, (∫ x, F x * W x z ∂μ) * ∫ y, G y * W y z ∂ν ∂γ := by
  have hm : AEStronglyMeasurable (fun q : (X × X) × Z => F q.1.1 * G q.1.2 * (W q.1.1 q.2 * W q.1.2 q.2)) ((μ.prod ν).prod γ) := by
    have h1 : Measurable fun q : (X × X) × Z => W q.1.1 q.2 := hW.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun q : (X × X) × Z => W q.1.2 q.2 := hW.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact ((hF.comp_fst (ν := ν)).mul (hG.comp_snd (μ := μ))).comp_fst.mul (h1.mul h2).aestronglyMeasurable
  have hI : Integrable (fun q : (X × X) × Z => F q.1.1 * G q.1.2 * (W q.1.1 q.2 * W q.1.2 q.2)) ((μ.prod ν).prod γ) := by
    refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall fun p => (hi p.1 p.2).const_mul (F p.1 * G p.2), ?_⟩
    refine hFG.norm.congr (Filter.Eventually.of_forall fun p => ?_)
    have hk0 : 0 ≤ k p.1 p.2 := by
      rw [← hk]
      exact integral_nonneg fun z => mul_nonneg (hW0 _ _) (hW0 _ _)
    simp only [norm_mul, Real.norm_of_nonneg (hW0 _ _), Real.norm_of_nonneg hk0]
    rw [integral_const_mul, hk]
  have hinner : ∀ z, ∫ p : X × X, F p.1 * G p.2 * (W p.1 z * W p.2 z) ∂μ.prod ν = (∫ x, F x * W x z ∂μ) * ∫ y, G y * W y z ∂ν := fun z => by
    rw [← integral_prod_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  refine ⟨hI.integral_prod_right.congr (Filter.Eventually.of_forall hinner), ?_⟩
  calc
    _ = ∫ p : X × X, ∫ z, F p.1 * G p.2 * (W p.1 z * W p.2 z) ∂γ ∂μ.prod ν := by simp only [integral_const_mul, hk]
    _ = ∫ z, ∫ p : X × X, F p.1 * G p.2 * (W p.1 z * W p.2 z) ∂μ.prod ν ∂γ := by rw [← integral_prod _ hI, integral_prod_symm _ hI]
    _ = _ := by simp only [hinner]

/-- The Schwarz inequality for two functions of which only the products are known to be integrable. -/
theorem integral_mul_sq_le {f g : Z → ℝ} (hff : Integrable (fun z => f z * f z) γ) (hfg : Integrable (fun z => f z * g z) γ)
    (hgg : Integrable (fun z => g z * g z) γ) : (∫ z, f z * g z ∂γ) ^ 2 ≤ (∫ z, f z * f z ∂γ) * ∫ z, g z * g z ∂γ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ z, f z * f z ∂γ) * (t * t) + (2 * ∫ z, f z * g z ∂γ) * t + ∫ z, g z * g z ∂γ := fun t => by
    have h0 : 0 ≤ ∫ z, (t * t) * (f z * f z) + (2 * t) * (f z * g z) + g z * g z ∂γ :=
      integral_nonneg fun z => by
        have := mul_self_nonneg (t * f z + g z)
        simp only [Pi.zero_apply]
        linarith only [this]
    have h1 : Integrable (fun z => (t * t) * (f z * f z) + (2 * t) * (f z * g z)) γ := (hff.const_mul _).add (hfg.const_mul _)
    rw [integral_add h1 hgg, integral_add (hff.const_mul _) (hfg.const_mul _), integral_const_mul, integral_const_mul] at h0
    linarith only [h0]
  have := discrim_le_zero h
  rw [discrim] at this
  linarith only [this]

end Phi44Eps.Proofs.ReflectedCoupling
