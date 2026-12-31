module

public import Phi44.Proofs.S12.Metric.DerivativeSplit
public import Phi44.Proofs.S12.Metric.FreshLinkErrors
public import Phi44.Proofs.S12.Metric.OldDerivativeError
public import Phi44.Proofs.S12.Metric.GaussianContraction

/-!
# The derivative estimate for one transported-form step

This sums the Gaussian term, the three old link errors, and the fresh
terms on each link, as in paper lines 3953–3968.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField (b * N))}

private theorem metric_growth_pair_swap {r : ℝ} {M : ℕ} [NeZero M]
    (x y : TorusSite M) (s : TorusField M) :
    envGrowth r 1 ![x, y] s = envGrowth r 1 ![y, x] s := by
  simp only [envGrowth, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact sum_congr rfl fun p _ => by rw [add_comm (torusDist p x) (torusDist p y)]

private theorem metric_growth_triple_append {r : ℝ} (y₁ y₂ y : TorusSite N) (s : TorusField N) :
    envGrowth r 1 (Fin.snoc ![y₁, y₂] y) s = envGrowth r 1 ![y, y₁, y₂] s := by
  have he : Fin.snoc ![y₁, y₂] y = ![y₁, y₂, y] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  have hsum (p : TorusSite N) (xs : Fin 3 → TorusSite N) :
      ∑ i, torusDist p (xs i) = torusDist p (xs 0) + torusDist p (xs 1) + torusDist p (xs 2) :=
    Fin.sum_univ_three _
  simp only [envGrowth, Pi.one_apply, one_mul, hsum]
  refine sum_congr rfl fun p _ => ?_
  change exp (-r * (torusDist p y₁ + torusDist p y₂ + torusDist p y)) * _ =
    exp (-r * (torusDist p y + torusDist p y₁ + torusDist p y₂)) * _
  rw [add_comm (torusDist p y₁ + torusDist p y₂) (torusDist p y), ← add_assoc]

/-- Quantitative one-step derivative bound. The factor `1/b` is kept
on the Gaussian term. The other coefficients may depend on `b`, with
one factor of `A` from the error or derivative of a link. -/
public theorem metric_derivative_one_step {r c A B D D₁ K L L₁ L₂ : ℝ}
    (hr : 0 < r) (hc : 8 * r ≤ c) (hb : 64 ≤ (b : ℝ))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hD₁ : 0 ≤ D₁)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (s : TorusField N)
    (J₀ : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (J : TorusField N → TorusField (b * N) →
      Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (Q : TorusField (b * N) →
      Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (h₀ : ∀ u v, |J₀ u v| ≤ (K / b) * exp (-c * torusDist u (scaleSite b v) / b))
    (h₀' : K / b ≤ B)
    (hJ : ∀ φ u v, |J s φ u v| ≤ B * exp (-c * torusDist u (scaleSite b v) / b))
    (hJm : ∀ u v, AEStronglyMeasurable (fun φ => J s φ u v) μ)
    (hJ₁ : ∀ φ u v, DifferentiableAt ℝ (fun w => J s w u v) φ)
    (hJ₂ : ∀ φ u v, DifferentiableAt ℝ (fun t => J t φ u v) s)
    (hQ : ∀ φ u v, DifferentiableAt ℝ (fun w => Q w u v) φ)
    (hq : ∀ φ u v, |Q φ u v| ≤ D * envGrowth (r / 4) 1 ![u, v] φ)
    (hq₁ : ∀ φ x u v, |sitePartial x (fun w => Q w u v) φ| ≤
      D₁ * envGrowth r 1 ![x, u, v] (fun w => φ w / 2))
    (hqm₁ : ∀ x u v, AEStronglyMeasurable (fun φ => sitePartial x (fun w => Q w u v) φ) μ)
    (hE : ∀ u v, MemLp (fun φ => J s φ u v - J₀ u v) 2 μ ∧
      lpNorm (fun φ => J s φ u v - J₀ u v) 2 μ ≤
        A * exp (-c * torusDist u (scaleSite b v) / b) * envGrowth (2 * r) 1 ![v] (fun w => s w / 4))
    (hF : ∀ x u v, MemLp (fun φ => sitePartial x (fun w => J s w u v) φ) 2 μ ∧
      lpNorm (fun φ => sitePartial x (fun w => J s w u v) φ) 2 μ ≤
        A * exp (-c * torusDist u (scaleSite b v) / b) *
          (exp (-c * torusDist x (scaleSite b v) / b) * envGrowth (2 * r) 1 ![v] (fun w => s w / 4)))
    (hC : ∀ y u v, MemLp (fun φ => sitePartial y (fun t => J t φ u v) s) 2 μ ∧
      lpNorm (fun φ => sitePartial y (fun t => J t φ u v) s) 2 μ ≤
        A * exp (-c * torusDist u (scaleSite b v) / b) *
          (exp (-c * torusDist v y) * envGrowth (2 * r) 1 ![v] (fun w => s w / 4)))
    (hm : ∀ u : TorusSite (b * N), Integrable (fun φ => exp (|φ u| / 2)) μ ∧
      ∫ φ, exp (|φ u| / 2) ∂μ ≤
        L * ∑ q, exp (-c * torusDist u (scaleSite b q) / b + |s q| / 4))
    (hm₁ : ∀ u : TorusSite (b * N), MemLp (fun φ => exp |(1 / 2 : ℝ) * φ u|) 2 μ ∧
      lpNorm (fun φ => exp |(1 / 2 : ℝ) * φ u|) 2 μ ≤
        L₁ * ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|)
    (hm₂ : ∀ u : TorusSite (b * N), MemLp (fun φ => exp |φ u|) 2 μ ∧
      lpNorm (fun φ => exp |φ u|) 2 μ ≤
        L₂ * ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|)
    (y y₁ y₂ : TorusSite N) :
    let F := fun t φ => ((J t φ)ᵀ * Q φ * J t φ) y₁ y₂
    let G := fun φ =>
      (∑ x, J s φ x y * sitePartial x (F s) φ) + sitePartial y (fun t => F t φ) s
    let C₀ := (K ^ 3 * L * coerciveExpMass (r / 2) ^ 4 * exp (16 * r)) / b * D₁
    let C₁ := (A * B ^ 2) * (D₁ * L₁) * (b : ℝ) ^ 4 *
      (coerciveExpMass (r / 2) ^ 4 * exp (32 * r)) * (2 * coerciveExpMass r ^ 2)
    let C₂ := (A * B) * (D * L₂) * (b : ℝ) ^ 4 *
      (coerciveExpMass (r / 4 / 2) ^ 3 * exp (48 * r)) *
      (1 + B * coerciveExpMass (c / (2 * b))) * (2 * coerciveExpMass r ^ 2)
    Integrable G μ ∧ ((b : ℝ) ^ 2)⁻¹ * |∫ φ, G φ ∂μ| ≤
      (C₀ + ((b : ℝ) ^ 2)⁻¹ * (3 * C₁ + 2 * C₂)) * envGrowth r 1 ![y, y₁, y₂] (fun w => s w / 2) := by
  intro F G C₀ C₁ C₂
  let ys : Fin 3 → TorusSite N := ![y, y₁, y₂]
  let S := envGrowth r 1 ys (fun w => s w / 2)
  let dQ := fun (xs : Fin 3 → TorusSite (b * N)) φ =>
    sitePartial (xs 0) (fun w => Q w (xs 1) (xs 2)) φ
  let G₀ := fun φ : TorusField (b * N) => ∑ xs, (∏ i, J₀ (xs i) (ys i)) * dQ xs φ
  let G₁ := fun φ => ∑ xs, ((∏ i, J s φ (xs i) (ys i)) - ∏ i, J₀ (xs i) (ys i)) * dQ xs φ
  let fresh := fun (u v : TorusSite N) (P : TorusField (b * N) → Matrix
      (TorusSite (b * N)) (TorusSite (b * N)) ℝ) φ =>
    (∑ x₁, ∑ x₂, sitePartial y (fun t => J t φ x₁ u) s * P φ x₁ x₂ * J s φ x₂ v) +
      ∑ x, ∑ x₁, ∑ x₂, (J s φ x y * sitePartial x (fun w => J s w x₁ u) φ) * P φ x₁ x₂ * J s φ x₂ v
  have he (φ) : G φ = G₀ φ + G₁ φ + fresh y₁ y₂ Q φ + fresh y₂ y₁ (fun w => (Q w)ᵀ) φ := by
    have hh := metric_derivative_integrand_split J Q φ s y y₁ y₂ (hJ₁ φ) (hJ₂ φ) (hQ φ)
    have ho : (∑ xs, (∏ i, J s φ (xs i) (ys i)) * dQ xs φ) = G₀ φ + G₁ φ := by
      simp only [G₀, G₁, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    exact hh.trans (by rw [ho])
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le (by linarith only [hb])
  have hscale : 8 * r / (b : ℝ) ≤ (r / 4) / 2 := by
    apply (div_le_iff₀ hb₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb hr.le]
  have htuple (xs : Fin 3 → TorusSite (b * N)) : ![xs 0, xs 1, xs 2] = xs := by
    funext i
    fin_cases i <;> rfl
  have h0 := metric_gaussian_old_derivative hr (by linarith only [hc, hr])
    (by linarith only [hb]) hK hL hD₁ J₀ h₀ μ s hm dQ (fun xs => hqm₁ (xs 0) (xs 1) (xs 2))
    (fun xs φ => by simpa only [htuple xs] using hq₁ φ (xs 0) (xs 1) (xs 2)) ys
  have hs₁ (φ : TorusField (b * N)) : (fun w => (1 / 2 : ℝ) * φ w) = fun w => φ w / 2 := by
    funext w
    ring
  have hscale₁ : 4 * r / (b : ℝ) ≤ r / 2 := by
    apply (div_le_iff₀ hb₀).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb hr.le, hr]
  have h1 := metric_derivative_old_link_errors (μ := μ) (a := r) (z := 1 / 2) hr hr
    (by linarith only [hc, hr]) hscale₁
    hA hB hD₁ hL₁ ys s (fun i u => J₀ u (ys i)) (fun i u φ => J s φ u (ys i)) dQ
    (fun i u => (h₀ u (ys i)).trans (mul_le_mul_of_nonneg_right h₀' (exp_nonneg _)))
    (fun i u => hJm u (ys i)) (fun i u => ae_of_all _ fun φ => hJ φ u (ys i))
    (fun i u => hE u (ys i)) (fun xs => hqm₁ (xs 0) (xs 1) (xs 2))
    (fun xs φ => by
      simpa only [htuple xs, hs₁ φ] using hq₁ φ (xs 0) (xs 1) (xs 2)) hm₁
  have hFresh (u v : TorusSite N) (P : TorusField (b * N) →
      Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
      (hmP : ∀ x₁ x₂, AEStronglyMeasurable (fun φ => P φ x₁ x₂) μ)
      (hP : ∀ φ x₁ x₂, |P φ x₁ x₂| ≤ D * envGrowth (r / 4) 1 ![x₁, x₂] φ) :
      Integrable (fresh u v P) μ ∧
        |∫ φ, fresh u v P φ ∂μ| ≤ C₂ * envGrowth r 1 ![y, u, v] (fun w => s w / 2) := by
    have hh := metric_derivative_fresh_link_errors (μ := μ) (a := r / 4) (z := 1)
      (by positivity) hr hc hscale hA hB hD hL₂ u v y s (fun x φ => J s φ x v)
      (fun x φ => J s φ x y) (fun x φ => sitePartial y (fun t => J t φ x u) s)
      (fun x x₁ φ => sitePartial x (fun w => J s w x₁ u) φ)
      (fun x₁ x₂ φ => P φ x₁ x₂)
      (fun x => hJm x v) (fun x => hJm x y) (fun x => ae_of_all _ fun φ => hJ φ x v)
      (fun x φ => hJ φ x y) (fun x => hC y x u) (fun x x₁ => hF x x₁ u) hmP
      (fun x₁ x₂ φ => by simpa only [one_mul] using hP φ x₁ x₂)
      (fun x => by simpa only [one_mul] using hm₂ x)
    simpa only [fresh, C₂, metric_growth_triple_append] using hh
  have h2 := hFresh y₁ y₂ Q (fun u v =>
    (show Differentiable ℝ (fun φ => Q φ u v) from fun φ => hQ φ u v).continuous.aestronglyMeasurable) hq
  have h3 := hFresh y₂ y₁ (fun φ => (Q φ)ᵀ) (fun u v =>
    (show Differentiable ℝ (fun φ => Q φ v u) from fun φ => hQ φ v u).continuous.aestronglyMeasurable)
    (fun φ u v => by simpa only [Matrix.transpose_apply, metric_growth_pair_swap u v] using hq φ v u)
  have he3 : envGrowth r 1 ![y, y₂, y₁] (fun w => s w / 2) = S := by
    simp only [S, ys, envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_three]
    exact sum_congr rfl fun p _ => by
      change exp (-r * (torusDist p y + torusDist p y₂ + torusDist p y₁)) * _ =
        exp (-r * (torusDist p y + torusDist p y₁ + torusDist p y₂)) * _
      rw [add_right_comm (torusDist p y) (torusDist p y₂) (torusDist p y₁)]
  have h0i : Integrable G₀ μ := h0.1
  have h1i : Integrable G₁ μ := h1.1
  have hG : G = G₀ + G₁ + fresh y₁ y₂ Q + fresh y₂ y₁ (fun φ => (Q φ)ᵀ) := funext he
  rw [hG]
  refine ⟨((h0i.add h1i).add h2.1).add h3.1, ?_⟩
  have hi₀ := integral_add h0i h1i
  have hi₁ := integral_add (h0i.add h1i) h2.1
  have hi₂ := integral_add ((h0i.add h1i).add h2.1) h3.1
  simp only [Pi.add_apply] at hi₀ hi₁ hi₂ ⊢
  rw [hi₂, hi₁, hi₀]
  have h0' : ((b : ℝ) ^ 2)⁻¹ * |∫ φ, G₀ φ ∂μ| ≤ C₀ * S := by
    refine h0.2.trans ?_
    have hmass := (coerciveExpMass_pos (half_pos hr)).le
    have hCoef : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    refine mul_le_mul_of_nonneg_left ?_ hCoef
    simp only [S, envGrowth, Pi.one_apply, one_mul]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (exp_nonneg _)
    apply exp_le_exp.mpr
    simp only [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num),
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith only [abs_nonneg (s q)]
  have h1' : |∫ φ, G₁ φ ∂μ| ≤ 3 * C₁ * S := h1.2
  have h2' : |∫ φ, fresh y₁ y₂ Q φ ∂μ| ≤ C₂ * S := h2.2
  have h3' := h3.2
  rw [he3] at h3'
  let I₀ := ∫ φ, G₀ φ ∂μ
  let I₁ := ∫ φ, G₁ φ ∂μ
  let I₂ := ∫ φ, fresh y₁ y₂ Q φ ∂μ
  let I₃ := ∫ φ, fresh y₂ y₁ (fun w => (Q w)ᵀ) φ ∂μ
  have htriangle : |I₀ + I₁ + I₂ + I₃| ≤ |I₀| + 3 * C₁ * S + C₂ * S + C₂ * S :=
    (abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl h1')) h2')) h3')
  change ((b : ℝ) ^ 2)⁻¹ * |I₀ + I₁ + I₂ + I₃| ≤ _ * S
  refine (mul_le_mul_of_nonneg_left htriangle (inv_nonneg.mpr (sq_nonneg (b : ℝ)))).trans ?_
  simp only [mul_add]
  have hh := add_le_add_right (add_le_add_right (add_le_add_right h0'
    (((b : ℝ) ^ 2)⁻¹ * (3 * C₁ * S))) (((b : ℝ) ^ 2)⁻¹ * (C₂ * S)))
    (((b : ℝ) ^ 2)⁻¹ * (C₂ * S))
  convert hh using 1 <;> ring

end Phi44.Proofs
