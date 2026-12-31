module

public import Phi44.Defs.S7b.TransportedForm
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Product rule for the one-step transported-form integrand

The three fine-field terms and the two coarse-field terms in paper
lines 3953–3966 follow by differentiating each matrix entry. The estimates
on the two arguments of a link can then be applied to the appropriate term.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem metric_sitePartial_sum {X ι : Type*} [Fintype X] [DecidableEq X] (I : Finset ι)
    (F : ι → (X → ℝ) → ℝ) (x : X → ℝ) (z : X)
    (hF : ∀ i ∈ I, DifferentiableAt ℝ (F i) x) :
    sitePartial z (fun w => ∑ i ∈ I, F i w) x = ∑ i ∈ I, sitePartial z (F i) x := by
  simp only [sitePartial, fderiv_fun_sum hF, _root_.sum_apply]

private theorem metric_sitePartial_mul {X : Type*} [Fintype X] [DecidableEq X] {F G : (X → ℝ) → ℝ}
    (x : X → ℝ) (z : X) (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    sitePartial z (fun w => F w * G w) x = F x * sitePartial z G x + sitePartial z F x * G x := by
  rw [sitePartial, fderiv_fun_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul, sitePartial, mul_comm (G x)]

/-- The fine-field product rule in the derivative of e.transport. -/
public theorem metric_transport_fine_product
    (J : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (x : TorusField (b * N)) (z : TorusSite (b * N)) (y₁ y₂ : TorusSite N)
    (hJ : ∀ u y, DifferentiableAt ℝ (fun w => J w u y) x)
    (hQ : ∀ u v, DifferentiableAt ℝ (fun w => Q w u v) x) :
    sitePartial z (fun w => ((J w)ᵀ * Q w * J w) y₁ y₂) x =
      ∑ v, ∑ u, (
        sitePartial z (fun w => J w u y₁) x * Q x u v * J x v y₂ +
        J x u y₁ * sitePartial z (fun w => Q w u v) x * J x v y₂ +
        J x u y₁ * Q x u v * sitePartial z (fun w => J w v y₂) x) := by
  have h (u v) : DifferentiableAt ℝ (fun w => J w u y₁ * Q w u v * J w v y₂) x :=
    ((hJ u y₁).mul (hQ u v)).mul (hJ v y₂)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  rw [metric_sitePartial_sum univ _ x z (fun v _ => DifferentiableAt.fun_sum fun u _ => h u v)]
  refine sum_congr rfl fun v _ => ?_
  rw [metric_sitePartial_sum univ _ x z (fun u _ => h u v)]
  refine sum_congr rfl fun u _ => ?_
  have hd : DifferentiableAt ℝ (fun w => J w u y₁ * Q w u v) x := (hJ u y₁).mul (hQ u v)
  rw [metric_sitePartial_mul x z hd (hJ v y₂), metric_sitePartial_mul x z (hJ u y₁) (hQ u v)]
  ring

/-- The explicit coarse-field product rule in the derivative of e.transport. -/
public theorem metric_transport_coarse_product
    (J : TorusField N → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (Q : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (s : TorusField N) (y y₁ y₂ : TorusSite N)
    (hJ : ∀ u v, DifferentiableAt ℝ (fun t => J t u v) s) :
    sitePartial y (fun t => ((J t)ᵀ * Q * J t) y₁ y₂) s =
      ∑ v, ∑ u, (sitePartial y (fun t => J t u y₁) s * Q u v * J s v y₂ +
        J s u y₁ * Q u v * sitePartial y (fun t => J t v y₂) s) := by
  have h (u v) : DifferentiableAt ℝ (fun t => J t u y₁ * Q u v * J t v y₂) s :=
    ((hJ u y₁).mul_const (Q u v)).mul (hJ v y₂)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  rw [metric_sitePartial_sum univ _ s y (fun v _ => DifferentiableAt.fun_sum fun u _ => h u v)]
  refine sum_congr rfl fun v _ => ?_
  rw [metric_sitePartial_sum univ _ s y (fun u _ => h u v)]
  refine sum_congr rfl fun u _ => ?_
  rw [metric_sitePartial_mul s y ((hJ u y₁).mul_const (Q u v)) (hJ v y₂),
    metric_sitePartial_mul s y (hJ u y₁) (differentiableAt_const (Q u v))]
  simp only [sitePartial, fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, zero_add]
  ring

end Phi44.Proofs
