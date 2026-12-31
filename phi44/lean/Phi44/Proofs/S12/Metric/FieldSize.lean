module

public import Phi44.Proofs.S12.Metric.FieldVariation
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S7.Coercive.Geometry

/-!
# Size and centered fluctuation of the fine form

The derivative envelope in (e.Qhyp), integrated on the segment from
zero and against the fine law, gives (e.Qsize) and the fluctuation
estimate at paper line 3980.
-/

open Filter MeasureTheory Finset Real

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]

private theorem metric_growth_pair_lower {r : ℝ}
    (x y : TorusSite N) (φ : TorusField N) :
    exp (-r * torusDist x y) ≤ envGrowth r 1 ![x, y] φ := by
  let W := fun (p : TorusSite N) => exp (-r * (torusDist p x + torusDist p y))
  let G := fun (p : TorusSite N) => ∑ q, exp (-r * torusDist p q + |φ q|)
  have hh : W x * G x ≤ ∑ p, W p * G p := by
    refine single_le_sum (f := fun p => W p * G p) (fun p _ => ?_) (mem_univ x)
    exact mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  have hg : 1 ≤ G x := by
    refine le_trans ?_ (single_le_sum (fun q _ => exp_nonneg _) (mem_univ x))
    rw [coercive_dist_self, mul_zero, zero_add]
    exact one_le_exp (abs_nonneg _)
  calc
    _ = W x * 1 := by simp only [W, coercive_dist_self, zero_add, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (exp_nonneg _)
    _ ≤ _ := hh
    _ = _ := by
      simp only [W, G, envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]

/-- At each entry, the fine form and its mean are well defined. The
centered entry has one extra factor from the derivative bound. -/
public theorem metric_fine_field_size {r B E C : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hC : 0 ≤ C) (x y : TorusSite N)
    (f : TorusField N → ℝ) (hf : Differentiable ℝ f)
    (hpartial : ∀ φ u, |sitePartial u f φ| ≤ B * envGrowth r 1 ![u, x, y] (fun w => φ w / 2))
    (hExp : ∀ u : TorusSite N, Integrable (fun φ => exp |φ u|) μ)
    (hE' : ∀ u : TorusSite N, ∫ φ, exp |φ u| ∂μ ≤ E) :
    let K := 2 * convexExpMass r * (1 + E * convexExpMass r * convexExpMass (r / 2))
    Integrable f μ ∧
    (∀ φ, |f φ - ∫ w, f w ∂μ| ≤ K * B * envGrowth (r / 4) 1 ![x, y] φ) ∧
    (|(∫ φ, f φ ∂μ)| ≤ C * exp (-(r / 4) * torusDist x y) →
      ∀ φ, |f φ| ≤ (C + K * B) * envGrowth (r / 4) 1 ![x, y] φ) := by
  intro K
  have hm := transfer_field_variation_mean hr hB x y f hf hpartial μ hExp hE'
  have hn₁ : 0 ≤ 2 * convexExpMass r * B := by
    have hh := (convexExpMass_pos hr).le
    positivity
  have hn₂ : 0 ≤ E * convexExpMass r * convexExpMass (r / 2) := by
    have hh := (convexExpMass_pos hr).le
    have hi := (convexExpMass_pos (half_pos hr)).le
    positivity
  have hcenter (φ : TorusField N) : |f φ - ∫ w, f w ∂μ| ≤
      K * B * envGrowth (r / 4) 1 ![x, y] φ := by
    have hl := metric_growth_pair_lower (r := r / 4) x y φ
    have hl' : exp (-(r / 2) * torusDist x y) ≤ envGrowth (r / 4) 1 ![x, y] φ :=
      (exp_le_exp.mpr (by nlinarith only [mul_nonneg hr.le (coercive_dist_nonneg x y)])).trans hl
    have he := envGrowth_antitone_rate (r := r / 4) (r' := r)
      (by linarith only [hr]) (w := 1) (fun _ => by simp) ![x, y] φ
    have h₀ := transfer_field_variation hr hB x y f hf hpartial φ
    rw [show f φ - ∫ w, f w ∂μ = (f φ - f 0) - ((∫ w, f w ∂μ) - f 0) by ring]
    have hA := (abs_sub _ _).trans (add_le_add h₀ hm.2)
    refine hA.trans ((add_le_add (mul_le_mul_of_nonneg_left he hn₁)
      (mul_le_mul_of_nonneg_left hl' (mul_nonneg hn₁ hn₂))).trans_eq ?_)
    dsimp only [K]
    ring
  refine ⟨hm.1, hcenter, fun hm₀ φ => ?_⟩
  have hl := metric_growth_pair_lower (r := r / 4) x y φ
  rw [show f φ = (f φ - ∫ w, f w ∂μ) + ∫ w, f w ∂μ by ring]
  refine (abs_add_le ..).trans ((add_le_add (hcenter φ)
    (hm₀.trans (mul_le_mul_of_nonneg_left hl hC))).trans_eq ?_)
  ring

end Phi44.Proofs
