module

public import Phi44.Proofs.S12.Metric.LinkDerivativeStep
public import Phi44.Proofs.S12.Metric.InductionConstants

/-!
# The derivative induction with its constant order

At paper line 3968 the Gaussian term is made small before choosing
the large induction constant. The remaining terms are proportional
to the fine coupling and are absorbed after the bound on that constant.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs

/-- The coefficient of the old derivative, before division by the
blocking factor. It depends only on the absolute input constants. -/
@[expose] public noncomputable def metric_gaussian_cost (r K c₀ A₀ C : ℝ) : ℝ :=
  K ^ 3 * (2 * exp (C / 4 + A₀ + 4 * c₀)) * coerciveExpMass (r / 2) ^ 4 * exp (16 * r)

/-- A bound for the old and fresh error coefficients after blocking. -/
@[expose] public noncomputable def metric_derivative_cost (b r c A B c₀ A₀ C : ℝ) : ℝ :=
  let L := √(2 * exp (4 * C + A₀ + 4 * c₀))
  ((b ^ 2)⁻¹ *
    (3 * ((A * B ^ 2) * L * b ^ 4 * (coerciveExpMass (r / 2) ^ 4 * exp (32 * r)) *
      (2 * coerciveExpMass r ^ 2)) +
    2 * ((A * B) * L * b ^ 4 * (coerciveExpMass (r / 4 / 2) ^ 3 * exp (48 * r)) *
      (1 + B * coerciveExpMass (c / (2 * b))) * (2 * coerciveExpMass r ^ 2))))

/-- With the fine form bounded by twice the induction constant,
the derivative estimate propagates on native fine and coarse sites. -/
public theorem metric_derivative_propagation {b N : ℕ} [NeZero b] [NeZero N]
    (hGrad : ConditionalExpectation.Gradient.Stmt) (hSmooth : TransferMatrix.SmoothInParameters.Stmt)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {cH : ℝ} (hcH : 0 < cH)
    (hH : ∀ s : TorusField N, HessianGE cH (conditionalPotential b V s))
    (hDens : ∀ s : TorusField N, HasGibbsDensity (conditionalPotential b V s))
    {r c A B K c₀ ζ C A₀ K₁ g g' : ℝ}
    (hr : 0 < r) (hc : 8 * r ≤ c) (hb : 64 ≤ (b : ℝ))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hK₁ : 0 < K₁)
    (hg : 0 ≤ g) (hc₀ : 0 < c₀) (hcc : c ≤ c₀ / 2)
    (hC : 0 ≤ C) (hA₀ : 8 * C ≤ A₀) (haA : 2 ≤ A₀)
    (hsmall : A₀ * (b : ℝ) ^ (-ζ) * (exp (4 * c₀) * coerciveExpMass (c₀ / 2)) ≤ 1)
    (hgauss : 8 * metric_gaussian_cost r K c₀ A₀ C ≤ b)
    (hKlarge : 16 * metric_derivative_cost b r c A B c₀ A₀ C ≤ K₁)
    (hgsmall : 4 * metric_derivative_cost b r c A B c₀ A₀ C * g ≤ 1)
    (hcoup : g ≤ 2 * g')
    (J₀ : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (Qnext : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hJ₀ : ∀ u v, |J₀ u v| ≤ (K / b) * exp (-c * torusDist u (scaleSite b v) / b))
    (hK' : K / b ≤ B) (hJp : MetricLinkProfiles J₀ J V c (A * g) B) (hJ : IsLink b V J)
    (hQ : ∃ K' a : ℝ, ∀ u v, ContDiff ℝ 1 (fun w => Q w u v) ∧
      ∀ φ, |Q φ u v| + ‖fderiv ℝ (fun w => Q w u v) φ‖ ≤ K' * exp (a * ‖φ‖))
    (hq : ∀ φ u v, |Q φ u v| ≤ (2 * K₁) * envGrowth (r / 4) 1 ![u, v] φ)
    (hq₁ : ∀ φ x u v, |sitePartial x (fun w => Q w u v) φ| ≤
      (K₁ ^ 2 * g) * envGrowth r 1 ![x, u, v] (fun w => φ w / 2))
    (hEq : ∀ s y z, Qnext s y z = ((b : ℝ) ^ 2)⁻¹ *
      ∫ φ, ((J s φ)ᵀ * Q φ * J s φ) y z ∂conditionalLaw b V s)
    (hmean : ∀ (s : TorusField N) (u : TorusSite (b * N)),
      |∫ φ, φ u ∂conditionalLaw b V s| ≤
      1 + C * (b : ℝ) ^ (-ζ) * ∑ y, exp (-c₀ * torusDist u (scaleSite b y) / b) * |s y|)
    (hsub : ∀ (s : TorusField N) (u : TorusSite (b * N)) (t : ℝ),
      Integrable (fun φ => exp (t * (φ u - ∫ w, w u ∂conditionalLaw b V s))) (conditionalLaw b V s) ∧
      ∫ φ, exp (t * (φ u - ∫ w, w u ∂conditionalLaw b V s)) ∂conditionalLaw b V s ≤ exp (C * t ^ 2)) :
    ∀ s y y₁ y₂, |sitePartial y (fun w => Qnext w y₁ y₂) s| ≤
      (K₁ ^ 2 * g') * envGrowth r 1 ![y, y₁, y₂] (fun w => s w / 2) := by
  intro s y y₁ y₂
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have he : 0 ≤ envGrowth r 1 ![y, y₁, y₂] (fun w => s w / 2) := by
    simp only [envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  have hh := metric_link_derivative_step hGrad hSmooth hV hcH hH hDens hr hc hb
    (mul_nonneg hA hg) hB (by positivity) (mul_nonneg (sq_nonneg K₁) hg)
    hK hc₀ hcc hC hA₀ haA hsmall J₀ J Q Qnext hJ₀ hK' hJp hJ hQ hq hq₁ hEq
    s (hmean s) (hsub s) y y₁ y₂
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ he)
  try dsimp only
  refine le_trans ?_ (metric_derivative_absorb hb' hK₁ hg hgauss hKlarge hgsmall hcoup)
  unfold metric_gaussian_cost metric_derivative_cost
  try dsimp only
  let L := √(2 * exp (4 * C + A₀ + 4 * c₀))
  let p := A * B ^ 2 * (b : ℝ) ^ 4 * (coerciveExpMass (r / 2) ^ 4 * exp (32 * r)) *
    (2 * coerciveExpMass r ^ 2) * L
  let q := A * B * (b : ℝ) ^ 4 * (coerciveExpMass (r / 4 / 2) ^ 3 * exp (48 * r)) *
    (1 + B * coerciveExpMass (c / (2 * b))) * (2 * coerciveExpMass r ^ 2) * L
  have hq₀ : 0 ≤ q := by
    have hc' : 0 < c := (by positivity : 0 < 8 * r).trans_le hc
    have h₁ := (coerciveExpMass_pos (show 0 < r / 4 / 2 by positivity)).le
    have h₂ := (coerciveExpMass_pos (show 0 < c / (2 * (b : ℝ)) by positivity)).le
    dsimp only [q, L]
    positivity
  have hp₀ : 0 ≤ p := by dsimp only [p, L]; positivity
  have hmul := mul_nonneg (sq_nonneg K₁) (sq_nonneg g)
  have hn := mul_nonneg (inv_nonneg.mpr (sq_nonneg (b : ℝ)))
    (add_nonneg (mul_nonneg (show 0 ≤ 2 * q by positivity) hmul)
      (mul_nonneg (show 0 ≤ 3 * p by positivity) (by positivity : 0 ≤ g * (2 * K₁))))
  apply sub_nonneg.mp
  convert hn using 1
  try dsimp only [p, q, L]
  ring

end Phi44.Proofs
