module

public import Phi44.Proofs.S12.Metric.DerivativeMonomial

/-!
# The three link errors multiplying the old derivative

In paper line 3964 the difference of the link products is written as
a telescoping sum. Each product then has a single marked factor
and the other two links have pointwise exponential bounds.
-/

open Filter MeasureTheory Finset Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField (b * N))}

private theorem metric_old_three_links (L J : Fin 3 → ℝ) :
    (∏ i, L i) - (∏ i, J i) =
      ∑ i₀ : Fin 3, (∏ i ∈ univ.erase i₀, if i < i₀ then L i else J i) * (L i₀ - J i₀) := by
  have h₀ : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have h₁ : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have h₂ : (univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [Fin.sum_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, h₀, h₁, h₂]
  rw [prod_pair (by decide : (1 : Fin 3) ≠ 2), prod_pair (by decide : (0 : Fin 3) ≠ 2),
    prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  norm_num only [show ¬(1 : Fin 3) < 0 by decide, show ¬(2 : Fin 3) < 0 by decide,
    show (0 : Fin 3) < 1 by decide, show ¬(2 : Fin 3) < 1 by decide,
    show (0 : Fin 3) < 2 by decide, show (1 : Fin 3) < 2 by decide, ite_true, ite_false]
  ring

/-- The non-Gaussian part of the old derivative at paper lines 3955
and 3964, with integrability and the half-field envelope. -/
public theorem metric_derivative_old_link_errors {a r c A B D K z : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : 4 * r ≤ c) (hb : 4 * r / (b : ℝ) ≤ a / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (ys : Fin 3 → TorusSite N) (s : TorusField N)
    (J : Fin 3 → TorusSite (b * N) → ℝ)
    (L : Fin 3 → TorusSite (b * N) → TorusField (b * N) → ℝ)
    (Q : (Fin 3 → TorusSite (b * N)) → TorusField (b * N) → ℝ)
    (hJ : ∀ i u, |J i u| ≤ B * exp (-c * torusDist u (scaleSite b (ys i)) / b))
    (hLm : ∀ i u, AEStronglyMeasurable (L i u) μ)
    (hL : ∀ i u, ∀ᵐ φ ∂μ, |L i u φ| ≤ B * exp (-c * torusDist u (scaleSite b (ys i)) / b))
    (hE : ∀ i u, MemLp (fun φ => L i u φ - J i u) 2 μ ∧
      lpNorm (fun φ => L i u φ - J i u) 2 μ ≤
        A * exp (-c * torusDist u (scaleSite b (ys i)) / b) *
          envGrowth (2 * r) 1 ![ys i] (fun w => s w / 4))
    (hQm : ∀ xs, AEStronglyMeasurable (Q xs) μ)
    (hQ : ∀ xs φ, |Q xs φ| ≤ D * envGrowth a 1 xs (fun u => z * φ u))
    (hsite : ∀ u : TorusSite (b * N), MemLp (fun φ => exp |z * φ u|) 2 μ ∧
      lpNorm (fun φ => exp |z * φ u|) 2 μ ≤ K *
        ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|) :
    let F := fun φ => ∑ xs, ((∏ i, L i (xs i) φ) - (∏ i, J i (xs i))) * Q xs φ
    let C := (A * B ^ 2) * (D * K) * (b : ℝ) ^ 4 *
      (coerciveExpMass (a / 2) ^ 4 * exp (32 * r)) * (2 * coerciveExpMass r ^ 2)
    Integrable F μ ∧ |∫ φ, F φ ∂μ| ≤ 3 * C * envGrowth r 1 ys (fun y => s y / 2) := by
  intro F C
  let G := fun (i₀ : Fin 3) φ => ∑ xs,
    (∏ i ∈ univ.erase i₀, if i < i₀ then L i (xs i) φ else J i (xs i)) *
      (L i₀ (xs i₀) φ - J i₀ (xs i₀)) * Q xs φ
  have hg (i₀ : Fin 3) : Integrable (G i₀) μ ∧
      |∫ φ, G i₀ φ ∂μ| ≤ C * envGrowth r 1 ys (fun y => s y / 2) := by
    let J' := fun i u φ => if i < i₀ then L i u φ else J i u
    have hm (i u) : AEStronglyMeasurable (J' i u) μ := by
      by_cases hi : i < i₀
      · simpa only [J', ite_eq_left hi] using hLm i u
      · simpa only [J', ite_eq_right hi] using
          (aestronglyMeasurable_const (b := J i u) (μ := μ))
    have hj (i u) : ∀ᵐ φ ∂μ, |J' i u φ| ≤ B * exp (-c * torusDist u (scaleSite b (ys i)) / b) := by
      by_cases hi : i < i₀
      · simpa only [J', ite_eq_left hi] using hL i u
      · simpa only [J', ite_eq_right hi] using (ae_of_all μ fun _ => hJ i u)
    let S := envGrowth (2 * r) 1 ![ys i₀] (fun w => s w / 4)
    have hS : 0 ≤ S := by
      simp only [S, envGrowth, Pi.one_apply, one_mul]
      exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
    have hg₀ := metric_derivative_marked_link (r := 2 * r) ha (by positivity)
      (by linarith only [hc])
      (by simpa only [show (2 : ℝ) * (2 * r) = 4 * r by ring] using hb) hA hB hD hK hS ys i₀ s
      J' (fun xs φ => L i₀ (xs i₀) φ - J i₀ (xs i₀)) Q hm hj
      (fun xs => hE i₀ (xs i₀)) hQm hQ hsite
    let C₀ := (A * B ^ 2) * (D * K) * (b : ℝ) ^ 4 *
      (coerciveExpMass (a / 2) ^ 4 * exp (32 * r))
    have h₀ : Integrable (G i₀) μ ∧
        |∫ φ, G i₀ φ ∂μ| ≤ C₀ * envGrowth (2 * r) 1 ys (fun y => s y / 4) * S := by
      simpa only [G, J', C₀, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat,
        show (4 : ℝ) * (2 * r) * (3 + 1) = 32 * r by ring] using hg₀
    exact ⟨h₀.1, metric_derivative_old_error (A := C₀) hr (by dsimp [C₀]; positivity) ys i₀ s h₀.2⟩
  have he : F = fun φ => ∑ i, G i φ := by
    funext φ
    simp only [F, G, metric_old_three_links, sum_mul]
    rw [sum_comm]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (hg i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hg i).1)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (hg i).2).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end Phi44.Proofs
