module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
public import Phi44Eps.Proofs.Foundations.Resolvent.Graph
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.Semigroup.Main

/-!
# The equation of the resolvent

Proof of `Phi44Eps.ResolventEquation.Stmt` (paper, lines 5832–5836 and 6163–6171). The resolvent is the first component of a projection on the closed graph; the identities are the weak equation and the
expansion of the squares.
-/

public section

open MeasureTheory Filter
open scoped Matrix ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs

namespace ResolventForm

variable {X : Type*} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)}

open Phi44Eps.Proofs.Semigroup (resolventCLM)

/-- The inner product of two fields multiplied by `B`. -/
theorem inner_matMul (B : Matrix X X ℝ) (V W : Lp (EuclideanSpace ℝ X) 2 μ) : ⟪matMul μ B V, matMul μ B W⟫_ℝ = ∫ φ, (B *ᵥ (V φ).ofLp) ⬝ᵥ (B *ᵥ (W φ).ofLp) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_matMul B V, coeFn_matMul B W] with φ h₁ h₂
  rw [h₁, h₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem gradientEnergy_eq (B : Matrix X X ℝ) (V : Lp (EuclideanSpace ℝ X) 2 μ) : gradientEnergy B μ V = ‖matMul μ B V‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matMul, gradientEnergy]
  simp only [normSq, dotProduct, pow_two]

/-- The constants are in the closed graph, with the gradient zero. -/
theorem const_mem [IsFiniteMeasure μ] (hμ : μ ≪ (volume : Measure (X → ℝ))) (B : Matrix X X ℝ) (c : ℝ) : WithLp.toLp 2 (Lp.const 2 μ c, (0 : Lp (EuclideanSpace ℝ X) 2 μ)) ∈ formGraph B μ 1 := by
  have hz : FormDomain.gradE (fun _ : X → ℝ => c) = fun _ => 0 := by
    ext φ x
    simp [FormDomain.gradE_apply]
  obtain ⟨h₁, h₂, h₃⟩ := FormDomain.hasFormGradient_of_locallyLipschitz hμ (LocallyLipschitz.const c) (memLp_const c) (by rw [hz]; exact MemLp.zero')
  have h₄ := mem_of_inFormDomain B h₃
  have e : h₂.toLp _ = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 (h₂.coeFn_toLp.trans (by rw [hz]; rfl))
  rw [e, map_zero] at h₄
  exact h₄

/-- The closed gradient is a function of the first component. -/
theorem eq_zero_of_mem {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U))
    (W : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) (h : WithLp.toLp 2 ((0 : Lp ℝ 2 (gibbsMeasure U)), W) ∈ formGraph B (gibbsMeasure U) 1) : W = 0 := by
  have h₁ : matMul (gibbsMeasure U) B⁻¹ W = 0 := (diffusionSemigroupProperties X B U hB hU _ rfl hP).1 _ (inFormDomain_of_mem hB h)
  rw [← matMul_inv hB W, h₁, map_zero]

/-- The resolvent preserves the mean. -/
theorem integral_resolvent [IsFiniteMeasure μ] (hμ : μ ≪ (volume : Measure (X → ℝ))) (B : Matrix X X ℝ) {κ : ℝ} (hκ : 0 < κ) (f : Lp ℝ 2 μ) : ∫ φ, resolventCLM B μ κ f φ ∂μ = ∫ φ, f φ ∂μ := by
  have h₁ := flux_inner B (κ := κ) f (const_mem hμ B 1)
  rw [inner_zero_right] at h₁
  have h₂ := (mul_eq_zero.1 h₁.symm).resolve_left hκ.ne'
  have h₃ (g : Lp ℝ 2 μ) : ⟪g, Lp.const 2 μ (1 : ℝ)⟫_ℝ = ∫ φ, g φ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℝ)] with φ h
    rw [h]
    simp
  rw [inner_sub_left, h₃, h₃] at h₂
  linarith only [h₂]

end ResolventForm

open ResolventForm in
theorem resolventEquation : Phi44Eps.ResolventEquation.Stmt := by
  intro X _ _ B U hB hU hP f κ hκ
  have hm := flux_mem (μ := gibbsMeasure U) B hκ f
  rw [Semigroup.resolventCLM_apply] at hm
  refine ⟨matMul _ B⁻¹ (flux B _ κ f), inFormDomain_of_mem hB hm, integral_resolvent (FormDomain.gibbsMeasure_ac U) B hκ f, fun F V hF => ?_⟩
  have h₁ := flux_inner B (κ := κ) f (mem_of_inFormDomain B hF)
  have h₂ := flux_inner B (κ := κ) f hm
  have hΓ : diffusionResponse B (gibbsMeasure U) κ f = ⟪f, f - diffusionResolvent B (gibbsMeasure U) κ f⟫_ℝ := ((diffusionSemigroupProperties X B U hB hU _ rfl hP).2 f).1 κ hκ
  rw [Semigroup.resolventCLM_apply] at h₁ h₂
  refine ⟨by rw [← inner_matMul, matMul_inv hB, h₁], ?_⟩
  rw [gradientEnergy_eq, gradientEnergy_eq, hΓ, map_sub, matMul_inv hB, norm_sub_sq_real (matMul _ B V), real_inner_comm (flux B _ κ f) (matMul _ B V), h₁, ← real_inner_self_eq_norm_sq (flux B _ κ f), h₂]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (matMul _ B V), ← real_inner_self_eq_norm_sq (F - _)]
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm F f, real_inner_comm (diffusionResolvent B (gibbsMeasure U) κ f) f, real_inner_comm (diffusionResolvent B (gibbsMeasure U) κ f) F]
  field_simp
  ring

end Phi44Eps.Proofs
