module

public import Phi44.Proofs.S12.Metric.DerivativeErrors
public import Phi44.Proofs.S12.Metric.ConditionalMoments

/-!
# A marked link in the differentiated recursion

A derivative of a link or the difference from a Gaussian link is the
marked factor of an integrand in paper lines 3964–3966. The other
links are bounded pointwise. Only the marked factor and the fine form
use conditional second norms.
-/

open Filter MeasureTheory Finset Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField (b * N))}

/-- Bound one product with a marked link. The extra deterministic factor
can be a coarse derivative leg or the two kernels of a fine derivative
leg, and the same theorem also applies with extra factor `1`. -/
public theorem metric_derivative_marked_link {k : ℕ} {a r c A B D L S z : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : 2 * r ≤ c) (hb : 2 * r / (b : ℝ) ≤ a / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (ys : Fin k → TorusSite N) (i₀ : Fin k) (s : TorusField N)
    (J : Fin k → TorusSite (b * N) → TorusField (b * N) → ℝ)
    (E Q : (Fin k → TorusSite (b * N)) → TorusField (b * N) → ℝ)
    (hJm : ∀ i u, AEStronglyMeasurable (J i u) μ)
    (hJ : ∀ i u, ∀ᵐ φ ∂μ, |J i u φ| ≤ B * exp (-c * torusDist u (scaleSite b (ys i)) / b))
    (hE : ∀ xs, MemLp (E xs) 2 μ ∧ lpNorm (E xs) 2 μ ≤
      A * exp (-c * torusDist (xs i₀) (scaleSite b (ys i₀)) / b) * S)
    (hQm : ∀ xs, AEStronglyMeasurable (Q xs) μ)
    (hQ : ∀ xs φ, |Q xs φ| ≤ D * envGrowth a 1 xs (fun u => z * φ u))
    (hsite : ∀ u : TorusSite (b * N), MemLp (fun φ => exp |z * φ u|) 2 μ ∧
      lpNorm (fun φ => exp |z * φ u|) 2 μ ≤ L *
        ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|) :
    let F := fun φ => ∑ xs, (∏ i ∈ univ.erase i₀, J i (xs i) φ) * E xs φ * Q xs φ
    Integrable F μ ∧ |∫ φ, F φ ∂μ| ≤
      ((A * B ^ (k - 1)) * (D * L) * (b : ℝ) ^ 4 *
        (coerciveExpMass (a / 2) ^ (k + 1) * exp (4 * r * (k + 1)))) *
          envGrowth r 1 ys (fun y => s y / 4) * S := by
  let edge := fun (i : Fin k) (u : TorusSite (b * N)) =>
    exp (-c * torusDist u (scaleSite b (ys i)) / b)
  let K₁ := fun (xs : Fin k → TorusSite (b * N)) => A * edge i₀ (xs i₀)
  let K₂ := fun (xs : Fin k → TorusSite (b * N)) => ∏ i ∈ univ.erase i₀, B * edge i (xs i)
  let G := fun (xs : Fin k → TorusSite (b * N)) φ => ∏ i ∈ univ.erase i₀, J i (xs i) φ
  have hk₁ (xs) : 0 ≤ K₁ xs := mul_nonneg hA (exp_nonneg _)
  have hk₂ (xs) : 0 ≤ K₂ xs := prod_nonneg fun _ _ => mul_nonneg hB (exp_nonneg _)
  have hk (xs) : K₁ xs * K₂ xs = (A * B ^ (k - 1)) * ∏ i, edge i (xs i) := by
    have hc' : (univ.erase i₀).card = k - 1 := by
      rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have he := mul_prod_erase univ (fun i => edge i (xs i)) (mem_univ i₀)
    simp only [K₁, K₂, prod_mul_distrib, prod_const, hc']
    rw [← he]
    ring
  have hG (xs) : AEStronglyMeasurable (G xs) μ ∧ ∀ᵐ φ ∂μ, |G xs φ| ≤ K₂ xs := by
    constructor
    · exact Finset.aestronglyMeasurable_fun_prod _ fun i _ => hJm i (xs i)
    · have hJ' : ∀ᵐ φ ∂μ, ∀ i, |J i (xs i) φ| ≤ B * edge i (xs i) :=
        ae_all_iff.mpr (fun i => hJ i (xs i))
      filter_upwards [hJ'] with φ hφ
      simp only [G, K₂, abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hφ i)
  let d := fun u : TorusSite (b * N) =>
    L * ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|
  have hq (xs) : MemLp (Q xs) 2 μ ∧ lpNorm (Q xs) 2 μ ≤ (D * L) *
      ∑ x, exp (-a * ∑ i, torusDist x (xs i)) *
        ∑ u, exp (-a * torusDist x u) *
          ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4| := by
    have hEnv := metric_conditional_envelope_two (r := a) (a := z) xs μ d hsite
    have hh := hEnv.1.const_smul D
    have hdom (φ) : ‖Q xs φ‖ ≤ (D • (fun φ => envGrowth a 1 xs (fun u => z * φ u))) φ := by
      simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul] using hQ xs φ
    refine ⟨hh.of_le (hQm xs) (ae_of_all _ fun φ => (hdom φ).trans (le_abs_self _)),
      (lpNorm_mono_real hh hdom).trans ?_⟩
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hD]
    refine (mul_le_mul_of_nonneg_left hEnv.2 hD).trans_eq ?_
    dsimp only [d]
    simp_rw [mul_left_comm _ L, ← mul_sum]
    rw [mul_assoc D L]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  exact metric_derivative_product_envelope ha hr hc hb (mul_nonneg hA (pow_nonneg hB _))
    (mul_nonneg hD hL) hS ys s E Q G K₁ K₂ hk₁ hk₂ (fun xs => (hk xs).le) hE hG hq

end Phi44.Proofs
