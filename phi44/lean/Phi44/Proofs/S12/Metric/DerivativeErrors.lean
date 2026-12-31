module

public import Phi44.Proofs.S12.Metric.TransportEnvelope
public import Phi44.Proofs.S12.Metric.DerivativeTree
public import Phi44.Proofs.S12.Metric.MeanProducts

/-!
# Weighted conditional products in the differentiated recursion

Paper line 3964 treats the link error or derivative and the form as
the two square-integrable factors. Summing the fine endpoints leaves
one coarse envelope from each. The two envelopes are then combined
at their shared endpoint, as in line 3966.
-/

open Filter MeasureTheory Finset Real

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField (b * N))}

/-- Conditional Cauchy–Schwarz followed by transport of the fine envelope.
The deterministic factors from the bounded links and the error link are
combined in the product of the majorants `K₁` and `K₂`. -/
public theorem metric_derivative_product_envelope {k : ℕ} {a r c A D E : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : 2 * r ≤ c) (hb : 2 * r / (b : ℝ) ≤ a / 2)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (ys : Fin k → TorusSite N) (s : TorusField N)
    (F Q B : (Fin k → TorusSite (b * N)) → TorusField (b * N) → ℝ)
    (K₁ K₂ : (Fin k → TorusSite (b * N)) → ℝ)
    (hk₁ : ∀ xs, 0 ≤ K₁ xs) (hk₂ : ∀ xs, 0 ≤ K₂ xs)
    (hk : ∀ xs, K₁ xs * K₂ xs ≤ A *
      ∏ i, exp (-c * torusDist (xs i) (scaleSite b (ys i)) / b))
    (hF : ∀ xs, MemLp (F xs) 2 μ ∧ lpNorm (F xs) 2 μ ≤ K₁ xs * E)
    (hB : ∀ xs, AEStronglyMeasurable (B xs) μ ∧ ∀ᵐ φ ∂μ, |B xs φ| ≤ K₂ xs)
    (hQ : ∀ xs, MemLp (Q xs) 2 μ ∧ lpNorm (Q xs) 2 μ ≤ D *
      ∑ x, exp (-a * ∑ i, torusDist x (xs i)) *
        ∑ u, exp (-a * torusDist x u) *
          ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|) :
    let H := fun φ => ∑ xs, B xs φ * F xs φ * Q xs φ
    Integrable H μ ∧
      |∫ φ, H φ ∂μ| ≤
        (A * D * (b : ℝ) ^ 4 * (coerciveExpMass (a / 2) ^ (k + 1) * exp (4 * r * (k + 1)))) *
          envGrowth r 1 ys (fun y => s y / 4) * E := by
  let W := fun (xs : Fin k → TorusSite (b * N)) =>
    ∑ x, exp (-a * ∑ i, torusDist x (xs i)) *
      ∑ u, exp (-a * torusDist x u) *
        ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|
  let P := fun (xs : Fin k → TorusSite (b * N)) =>
    ∏ i, exp (-c * torusDist (xs i) (scaleSite b (ys i)) / b)
  let G := fun xs φ => B xs φ * F xs φ * Q xs φ
  have hW (xs) : 0 ≤ W xs := by
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (exp_nonneg _)))
  have hterm (xs) := metric_mean_product (hk₂ xs) (hF xs).1 (hQ xs).1 (hB xs).1 (hB xs).2
  have hi (xs) : Integrable (G xs) μ := (hterm xs).1
  have hmajor (xs) : |∫ φ, G xs φ ∂μ| ≤ (A * D * E) * (P xs * W xs) := by
    refine abs_integral_le_integral_abs.trans ((hterm xs).2.trans ?_)
    calc
      _ ≤ K₂ xs * ((K₁ xs * E) * (D * W xs)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hF xs).2 (hQ xs).2 lpNorm_nonneg
          (mul_nonneg (hk₁ xs) hE)) (hk₂ xs)
      _ = (K₁ xs * K₂ xs) * ((D * E) * W xs) := by ring
      _ ≤ (A * P xs) * ((D * E) * W xs) :=
        mul_le_mul_of_nonneg_right (hk xs) (mul_nonneg (mul_nonneg hD hE) (hW xs))
      _ = _ := by ring
  change Integrable (fun φ => ∑ xs, G xs φ) μ ∧ _
  refine ⟨integrable_finsetSum _ (fun xs _ => hi xs), ?_⟩
  rw [integral_finsetSum _ (fun xs _ => hi xs)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun xs _ => hmajor xs).trans ?_)
  rw [← mul_sum]
  have h := metric_transport_error_envelope_sum ha hr hc hb ys
    (fun q => exp |s q / 4|) (fun _ => exp_nonneg _)
  have he (p : TorusSite N) :
      ∑ q, exp (-r * torusDist p q) * exp |s q / 4| =
        ∑ q, exp (-r * torusDist p q + |s q / 4|) := by simp only [exp_add]
  simp only [he] at h
  have h' : (∑ xs, P xs * W xs) ≤
      (b : ℝ) ^ 4 * (coerciveExpMass (a / 2) ^ (k + 1) * exp (4 * r * (k + 1))) *
        envGrowth r 1 ys (fun y => s y / 4) := by
    simpa only [envGrowth, Pi.one_apply, one_mul] using h
  exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq (by ring)

/-- With no additional derivative index, the transported form derivative
and the marked link error share one coarse endpoint. -/
public theorem metric_derivative_old_error {k : ℕ} {r A : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (ys : Fin k → TorusSite N)
    (a : Fin k) (s : TorusField N) {x : ℝ}
    (h : |x| ≤ A * envGrowth (2 * r) 1 ys (fun z => s z / 4) *
      envGrowth (2 * r) 1 ![ys a] (fun z => s z / 4)) :
    |x| ≤ A * (2 * coerciveExpMass r ^ 2) * envGrowth r 1 ys (fun z => s z / 2) := by
  rw [mul_assoc] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_left (metric_error_growth_product hr ys a s) hA)

end Phi44.Proofs
