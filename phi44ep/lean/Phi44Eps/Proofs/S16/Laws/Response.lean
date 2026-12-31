module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The response of a diffusion under a permutation of the sites

Paper `paper/phi44eps.tex`, lines 6152–6163, for the translations of a torus. The response `⟨f, f − κ(κ − 𝓛)⁻¹f⟩` is a minimum over smooth functions (e.obs.var). A permutation of the sites
that preserves the mobility `Bᵀ B` maps these functions onto themselves and preserves the energy, so it preserves the response (`diffusionResponse_perm`). The bilinear form
`⟨f, f' − κ(κ − 𝓛)⁻¹f'⟩` is symmetric, so it is determined by its diagonal (`inner_response_perm`).
-/

public section

open MeasureTheory
open scoped ContDiff Matrix ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.ObsLaws

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `φ ↦ φ ∘ e`. -/
@[expose] noncomputable def permField (e : X ≃ X) : (X → ℝ) ≃L[ℝ] (X → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv

omit [DecidableEq X] in
theorem permField_apply (e : X ≃ X) (φ : X → ℝ) (x : X) : permField e φ x = φ (e x) := rfl

omit [DecidableEq X] in
private theorem integral_permField (e : X ≃ X) (μ : Measure (X → ℝ)) (F : (X → ℝ) → ℝ) : ∫ φ, F φ ∂μ.map (permField e) = ∫ φ, F (permField e φ) ∂μ :=
  integral_map_equiv (permField e).toHomeomorph.toMeasurableEquiv F

/-- `∂(F ∘ e)(φ)(e x) = ∂F(φ ∘ e)(x)`. -/
private theorem spinGradient_perm (e : X ≃ X) {F : (X → ℝ) → ℝ} (hF : Differentiable ℝ F) (φ : X → ℝ) (x : X) :
    spinGradient (fun ψ => F (permField e ψ)) φ (e x) = spinGradient F (permField e φ) x := by
  have h1 : HasFDerivAt (fun ψ => F (permField e ψ)) ((fderiv ℝ F (permField e φ)).comp (permField e : (X → ℝ) →L[ℝ] (X → ℝ))) φ :=
    (hF (permField e φ)).hasFDerivAt.comp φ (permField e).hasFDerivAt
  have h2 : permField e (Pi.single (e x) 1) = Pi.single x 1 := by
    funext y
    rw [permField_apply, Pi.single_apply, Pi.single_apply]
    simp only [e.injective.eq_iff]
  rw [spinGradient, spinGradient, h1.fderiv]
  exact congrArg (fderiv ℝ F (permField e φ)) h2

omit [DecidableEq X] in
private theorem sum_sq_eq (B : Matrix X X ℝ) (v : X → ℝ) : ∑ x, (B *ᵥ v) x ^ 2 = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  exact Finset.sum_congr rfl fun x _ => sq _

omit [DecidableEq X] in
private theorem quadratic_perm (e : X ≃ X) {S : Matrix X X ℝ} (hS : ∀ x y, S (e x) (e y) = S x y) (v : X → ℝ) : v ⬝ᵥ (S *ᵥ v) = (fun x => v (e x)) ⬝ᵥ (S *ᵥ fun x => v (e x)) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← e.sum_comp]
  simp only [hS]

private theorem dirichletEnergy_perm (e : X ≃ X) {B : Matrix X X ℝ} (hB : ∀ x y, (Bᵀ * B) (e x) (e y) = (Bᵀ * B) x y) (μ : Measure (X → ℝ)) {F : (X → ℝ) → ℝ}
    (hF : Differentiable ℝ F) : dirichletEnergy B (μ.map (permField e)) F = dirichletEnergy B μ fun φ => F (permField e φ) := by
  rw [dirichletEnergy, integral_permField, dirichletEnergy]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [sum_sq_eq]
  rw [quadratic_perm e hB (spinGradient (fun φ => F (permField e φ)) φ)]
  simp only [spinGradient_perm e hF]

omit [DecidableEq X] in
private theorem test_comp (L : (X → ℝ) ≃L[ℝ] (X → ℝ)) {F : (X → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F ∧ HasCompactSupport F) :
    ContDiff ℝ ∞ (fun φ => F (L φ)) ∧ HasCompactSupport fun φ => F (L φ) :=
  ⟨hF.1.comp L.contDiff, hF.2.comp_homeomorph L.toHomeomorph⟩

/-- The permutation of the test functions. -/
private noncomputable def testPerm (e : X ≃ X) : SpinTestFunction X ≃ SpinTestFunction X where
  toFun F := ⟨fun φ => F.1 (permField e φ), test_comp (permField e) F.2⟩
  invFun F := ⟨fun φ => F.1 ((permField e).symm φ), test_comp (permField e).symm F.2⟩
  left_inv F := Subtype.ext (funext fun φ => congrArg F.1 ((permField e).apply_symm_apply φ))
  right_inv F := Subtype.ext (funext fun φ => congrArg F.1 ((permField e).symm_apply_apply φ))

/-- The response of `f'` for the image of `μ` is the response of `f' ∘ e` for `μ`. -/
theorem diffusionResponse_perm (e : X ≃ X) {B : Matrix X X ℝ} (hB : ∀ x y, (Bᵀ * B) (e x) (e y) = (Bᵀ * B) x y) (μ : Measure (X → ℝ)) (κ : ℝ) {f f' : (X → ℝ) → ℝ}
    (hf : (fun φ => f' (permField e φ)) =ᵐ[μ] f) : diffusionResponse B (μ.map (permField e)) κ f' = diffusionResponse B μ κ f := by
  refine Equiv.iInf_congr (testPerm e) fun F => ?_
  have h1 : ∫ φ, (f' φ - F.1 φ) ^ 2 ∂μ.map (permField e) = ∫ φ, (f φ - F.1 (permField e φ)) ^ 2 ∂μ := by
    rw [integral_permField]
    refine integral_congr_ae ?_
    filter_upwards [hf] with φ hφ
    rw [← hφ]
  rw [h1, dirichletEnergy_perm e hB μ (F.2.1.differentiable (by simp))]
  rfl

/-- Polarisation: the form `⟨f, f' − κ(κ − 𝓛)⁻¹f'⟩` in terms of the response. -/
private theorem inner_eq_response (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) [IsFiniteMeasure μ] {κ : ℝ} (hκ : 0 < κ) (f f' : Lp ℝ 2 μ) :
    4 * ⟪f, f' - diffusionResolvent B μ κ f'⟫_ℝ = diffusionResponse B μ κ ⇑(f + f') - diffusionResponse B μ κ ⇑(f - f') := by
  have hs := Semigroup.inner_resolventCLM B (μ := μ) hκ f f'
  rw [Semigroup.diffusionResponse_eq B hκ, Semigroup.diffusionResponse_eq B hκ]
  simp only [← Semigroup.resolventCLM_apply, map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
  rw [hs, real_inner_comm f f', real_inner_comm f (Semigroup.resolventCLM B μ κ f')]
  ring

/-- **The form of the response under a permutation of the sites.** -/
theorem inner_response_perm (e : X ≃ X) {B : Matrix X X ℝ} (hB : ∀ x y, (Bᵀ * B) (e x) (e y) = (Bᵀ * B) x y) {μ μ' : Measure (X → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ' = μ.map (permField e)) {κ : ℝ} (hκ : 0 < κ) {f₁ f₂ : Lp ℝ 2 μ} {f₁' f₂' : Lp ℝ 2 μ'} (h₁ : (fun φ => f₁' (permField e φ)) =ᵐ[μ] f₁)
    (h₂ : (fun φ => f₂' (permField e φ)) =ᵐ[μ] f₂) : ⟪f₁', f₂' - diffusionResolvent B μ' κ f₂'⟫_ℝ = ⟪f₁, f₂ - diffusionResolvent B μ κ f₂⟫_ℝ := by
  subst hμ
  have hm : AEMeasurable (permField e) μ := (permField e).continuous.measurable.aemeasurable
  have hfin : IsFiniteMeasure (μ.map (permField e)) := Measure.isFiniteMeasure_map μ _
  have ha : (fun φ => (f₁' + f₂') (permField e φ)) =ᵐ[μ] ⇑(f₁ + f₂) := by
    filter_upwards [ae_of_ae_map hm (Lp.coeFn_add f₁' f₂'), Lp.coeFn_add f₁ f₂, h₁, h₂] with φ a1 a2 a3 a4
    rw [a1, a2, Pi.add_apply, Pi.add_apply, a3, a4]
  have hs : (fun φ => (f₁' - f₂') (permField e φ)) =ᵐ[μ] ⇑(f₁ - f₂) := by
    filter_upwards [ae_of_ae_map hm (Lp.coeFn_sub f₁' f₂'), Lp.coeFn_sub f₁ f₂, h₁, h₂] with φ a1 a2 a3 a4
    rw [a1, a2, Pi.sub_apply, Pi.sub_apply, a3, a4]
  have h3 := inner_eq_response B (μ.map (permField e)) hκ f₁' f₂'
  rw [diffusionResponse_perm e hB μ κ ha, diffusionResponse_perm e hB μ κ hs, ← inner_eq_response B μ hκ f₁ f₂] at h3
  exact mul_left_cancel₀ four_ne_zero h3

end Phi44Eps.Proofs.ObsLaws
