module

public import Phi44.Proofs.S12.Metric.DerivativeMonomial

/-!
# Fresh derivatives of the links

The terms in which the derivative falls on a link in paper line 3953
share the same estimate, whether the derivative acts on its fine or
coarse argument. The fine derivative site is summed first using the
two-link estimate of paper line 3966.
-/

open Filter MeasureTheory Finset Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField (b * N))}

private theorem metric_fresh_pair_sum {X : Type*} [Fintype X] (F : X → X → ℝ) :
    ∑ xs : Fin 2 → X, F (xs 0) (xs 1) = ∑ u, ∑ v, F u v := by
  calc
    _ = ∑ p : X × X, F p.1 p.2 := Fintype.sum_equiv (finTwoArrowEquiv X) _ _ (by intro; rfl)
    _ = _ := Fintype.sum_prod_type _

/-- A fresh pair term with its coarse derivative leg still factored out.
The derivative falls on the first link, with the opposite orientation
obtained by interchanging the endpoints and form indices. -/
public theorem metric_derivative_fresh_pair {a r c A B D L S z : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : 2 * r ≤ c) (hb : 2 * r / (b : ℝ) ≤ a / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (y₁ y₂ : TorusSite N) (s : TorusField N)
    (J E : TorusSite (b * N) → TorusField (b * N) → ℝ)
    (Q : TorusSite (b * N) → TorusSite (b * N) → TorusField (b * N) → ℝ)
    (hJm : ∀ u, AEStronglyMeasurable (J u) μ)
    (hJ : ∀ u, ∀ᵐ φ ∂μ, |J u φ| ≤ B * exp (-c * torusDist u (scaleSite b y₂) / b))
    (hE : ∀ u, MemLp (E u) 2 μ ∧ lpNorm (E u) 2 μ ≤
      A * exp (-c * torusDist u (scaleSite b y₁) / b) * S)
    (hQm : ∀ u v, AEStronglyMeasurable (Q u v) μ)
    (hQ : ∀ u v φ, |Q u v φ| ≤ D * envGrowth a 1 ![u, v] (fun w => z * φ w))
    (hsite : ∀ u : TorusSite (b * N), MemLp (fun φ => exp |z * φ u|) 2 μ ∧
      lpNorm (fun φ => exp |z * φ u|) 2 μ ≤ L *
        ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|) :
    let F := fun φ => ∑ u, ∑ v, E u φ * Q u v φ * J v φ
    Integrable F μ ∧ |∫ φ, F φ ∂μ| ≤
      ((A * B) * (D * L) * (b : ℝ) ^ 4 * (coerciveExpMass (a / 2) ^ 3 * exp (12 * r))) *
          envGrowth r 1 ![y₁, y₂] (fun y => s y / 4) * S := by
  let ys : Fin 2 → TorusSite N := ![y₁, y₂]
  let J' : Fin 2 → TorusSite (b * N) → TorusField (b * N) → ℝ :=
    fun i u φ => if i = 0 then 0 else J u φ
  have hJ'm (i : Fin 2) (u) : AEStronglyMeasurable (J' i u) μ := by
    by_cases h : i = 0
    · simpa only [J', ite_eq_left h] using (aestronglyMeasurable_const (b := (0 : ℝ)) (μ := μ))
    · simpa only [J', ite_eq_right h] using hJm u
  have hJ' (i : Fin 2) (u) : ∀ᵐ φ ∂μ, |J' i u φ| ≤
      B * exp (-c * torusDist u (scaleSite b (ys i)) / b) := by
    fin_cases i
    · refine ae_of_all _ fun φ => ?_
      change |(0 : ℝ)| ≤ B * exp _
      rw [abs_zero]
      exact mul_nonneg hB (exp_nonneg _)
    · simpa [J', ys] using hJ u
  have he (xs : Fin 2 → TorusSite (b * N)) : ![xs 0, xs 1] = xs := by
    funext j
    fin_cases j <;> rfl
  have hh := metric_derivative_marked_link ha hr hc hb hA hB hD hL hS ys 0 s J'
    (fun xs => E (xs 0)) (fun xs => Q (xs 0) (xs 1)) hJ'm hJ'
    (fun xs => hE (xs 0)) (fun xs => hQm (xs 0) (xs 1))
    (fun xs φ => by simpa only [he xs] using hQ (xs 0) (xs 1) φ) hsite
  have hu : (univ.erase (0 : Fin 2)) = {1} := by decide
  have he' (φ : TorusField (b * N)) :
      (∑ xs : Fin 2 → TorusSite (b * N),
        (∏ i ∈ univ.erase (0 : Fin 2), J' i (xs i) φ) * E (xs 0) φ * Q (xs 0) (xs 1) φ) =
        ∑ u, ∑ v, E u φ * Q u v φ * J v φ := by
    simp only [hu, prod_singleton, J', one_ne_zero, ite_false]
    rw [metric_fresh_pair_sum (fun u v => J v φ * E u φ * Q u v φ)]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  dsimp only at hh
  simp_rw [he'] at hh
  simpa only [ys, Nat.reduceSub, Nat.reduceAdd, pow_one, Nat.cast_ofNat,
    show (4 : ℝ) * r * (2 + 1) = 12 * r by ring] using hh

end Phi44.Proofs
