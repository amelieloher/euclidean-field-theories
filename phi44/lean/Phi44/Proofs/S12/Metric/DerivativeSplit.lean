module

public import Phi44.Proofs.S12.Metric.StepProduct

/-!
# Splitting the differentiated integrand

The term with the old derivative is written with all three link
indices in a single finite tuple. The fresh terms are grouped by
which link is differentiated, each with a fine and a coarse part.
This is the integrand in paper line 3953.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private def metric_fin_three_equiv (X : Type*) : (Fin 3 → X) ≃ X × X × X where
  toFun := fun xs => (xs 0, xs 1, xs 2)
  invFun := fun p => ![p.1, p.2.1, p.2.2]
  left_inv := by
    intro xs
    funext i
    fin_cases i <;> rfl
  right_inv := by intro p; rfl

private theorem metric_fin_three_sum {X : Type*} [Fintype X] (F : X → X → X → ℝ) :
    ∑ xs : Fin 3 → X, F (xs 0) (xs 1) (xs 2) = ∑ x, ∑ u, ∑ v, F x u v := by
  calc
    _ = ∑ p : X × X × X, F p.1 p.2.1 p.2.2 :=
      Fintype.sum_equiv (metric_fin_three_equiv X) _ _ (by intro; rfl)
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- Pointwise decomposition of the chain-rule integrand into the
old derivative and the two fresh derivatives. -/
public theorem metric_derivative_integrand_split
    (J : TorusField N → TorusField (b * N) →
      Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (Q : TorusField (b * N) →
      Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (φ : TorusField (b * N)) (s : TorusField N) (y y₁ y₂ : TorusSite N)
    (hJ₁ : ∀ u v, DifferentiableAt ℝ (fun w => J s w u v) φ)
    (hJ₂ : ∀ u v, DifferentiableAt ℝ (fun t => J t φ u v) s)
    (hQ : ∀ u v, DifferentiableAt ℝ (fun w => Q w u v) φ) :
    let F := fun t w => ((J t w)ᵀ * Q w * J t w) y₁ y₂
    let ys : Fin 3 → TorusSite N := ![y, y₁, y₂]
    let Old := ∑ xs : Fin 3 → TorusSite (b * N), (∏ i, J s φ (xs i) (ys i)) *
      sitePartial (xs 0) (fun w => Q w (xs 1) (xs 2)) φ
    let Fresh := fun u v (Qφ : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) =>
      (∑ x₁, ∑ x₂, sitePartial y (fun t => J t φ x₁ u) s * Qφ x₁ x₂ * J s φ x₂ v) +
      ∑ x, ∑ x₁, ∑ x₂, (J s φ x y * sitePartial x (fun w => J s w x₁ u) φ) *
        Qφ x₁ x₂ * J s φ x₂ v
    (∑ x, J s φ x y * sitePartial x (F s) φ) + sitePartial y (fun t => F t φ) s =
      Old + Fresh y₁ y₂ (Q φ) + Fresh y₂ y₁ (Q φ)ᵀ := by
  intro F ys Old Fresh
  have hf (x) := metric_transport_fine_product (J s) Q φ x y₁ y₂ hJ₁ hQ
  have hc := metric_transport_coarse_product (fun t => J t φ) (Q φ) s y y₁ y₂ hJ₂
  change (∑ x, J s φ x y * sitePartial x (fun w => ((J s w)ᵀ * Q w * J s w) y₁ y₂) φ) +
      sitePartial y (fun t => ((J t φ)ᵀ * Q φ * J t φ) y₁ y₂) s = _
  rw [hc]
  simp_rw [hf, sum_add_distrib, mul_add, mul_sum]
  have ho : Old = ∑ x, ∑ u, ∑ v,
      J s φ x y * (J s φ u y₁ * sitePartial x (fun w => Q w u v) φ * J s φ v y₂) := by
    simp only [Old, ys, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    change (∑ xs : Fin 3 → TorusSite (b * N), J s φ (xs 0) y * J s φ (xs 1) y₁ *
      J s φ (xs 2) y₂ * sitePartial (xs 0) (fun w => Q w (xs 1) (xs 2)) φ) = _
    rw [metric_fin_three_sum (fun x u v => J s φ x y * J s φ u y₁ * J s φ v y₂ *
      sitePartial x (fun w => Q w u v) φ)]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [ho]
  unfold Fresh
  simp only [Matrix.transpose_apply]
  have h₁ : (∑ x, ∑ v, ∑ u,
      J s φ x y * (sitePartial x (fun w => J s w u y₁) φ * Q φ u v * J s φ v y₂)) =
      ∑ x, ∑ u, ∑ v, (J s φ x y * sitePartial x (fun w => J s w u y₁) φ) *
        Q φ u v * J s φ v y₂ := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have h₂ : (∑ x, ∑ v, ∑ u,
      J s φ x y * (J s φ u y₁ * Q φ u v * sitePartial x (fun w => J s w v y₂) φ)) =
      ∑ x, ∑ v, ∑ u, (J s φ x y * sitePartial x (fun w => J s w v y₂) φ) *
        Q φ u v * J s φ u y₁ := by
    exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  have h₃ : (∑ x, ∑ v, ∑ u,
      J s φ x y * (J s φ u y₁ * sitePartial x (fun w => Q w u v) φ * J s φ v y₂)) =
      ∑ x, ∑ u, ∑ v, J s φ x y * (J s φ u y₁ * sitePartial x (fun w => Q w u v) φ * J s φ v y₂) :=
    sum_congr rfl fun _ _ => sum_comm
  have h₄ : (∑ v, ∑ u, sitePartial y (fun t => J t φ u y₁) s * Q φ u v * J s φ v y₂) =
      ∑ u, ∑ v, sitePartial y (fun t => J t φ u y₁) s * Q φ u v * J s φ v y₂ := sum_comm
  have h₅ : (∑ v, ∑ u, J s φ u y₁ * Q φ u v * sitePartial y (fun t => J t φ v y₂) s) =
      ∑ v, ∑ u, sitePartial y (fun t => J t φ v y₂) s * Q φ u v * J s φ u y₁ := by
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  simp only [sum_add_distrib]
  rw [h₁, h₂, h₃, h₄, h₅]
  abel

end Phi44.Proofs
