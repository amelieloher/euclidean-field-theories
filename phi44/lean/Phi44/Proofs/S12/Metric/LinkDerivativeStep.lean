module

public import Phi44.Proofs.S12.Metric.DerivativeEstimate
public import Phi44.Proofs.S12.Metric.ConditionalProfiles
public import Phi44.Proofs.S12.Metric.StepDerivative
import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S12.Metric.LinkSmooth

/-!
# The derivative of the actual transported form

The conditional chain rule and the moment estimates give the
one-step bound for the derivative in (e.Qhyp), with both field
arguments of each link accounted for.
-/

open Filter MeasureTheory Matrix Finset Real
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {V : TorusField (b * N) → ℝ}

/-- The profiles on the two arguments of a link at the conditional law,
with a rate suitable for the derivative induction. -/
public structure MetricLinkProfiles
    (J₀ : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (V : TorusField (b * N) → ℝ) (c A B : ℝ) : Prop where
  size : ∀ s φ u v, |J s φ u v| ≤ B * exp (-c * torusDist u (scaleSite b v) / b)
  error : ∀ s u v, eLpNorm (fun φ => J s φ u v - J₀ u v) 8 (conditionalLaw b V s) ≤
    ENNReal.ofReal (A * exp (-c * torusDist u (scaleSite b v) / b) *
      envGrowth c 1 ![v] (fun w => s w / 4))
  fine : ∀ s x u v, eLpNorm (fun φ => sitePartial x (fun w => J s w u v) φ)
      8 (conditionalLaw b V s) ≤ ENNReal.ofReal
    (A * exp (-c * (torusDist u (scaleSite b v) + torusDist x (scaleSite b v)) / b) *
      envGrowth c 1 ![v] (fun w => s w / 4))
  coarse : ∀ s y u v, eLpNorm (fun φ => sitePartial y (fun t => J t φ u v) s)
      8 (conditionalLaw b V s) ≤ ENNReal.ofReal
    (A * exp (-c * torusDist u (scaleSite b v) / b - c * torusDist v y) *
      envGrowth c 1 ![v] (fun w => s w / 4))

/-- The profiles remain valid at any smaller positive localization
rate. -/
public theorem metric_link_profiles_mono {c c' A B : ℝ}
    (hcc : c ≤ c') (hA : 0 ≤ A) (hB : 0 ≤ B)
    {J₀ : Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (h : MetricLinkProfiles J₀ J V c' A B) : MetricLinkProfiles J₀ J V c A B := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have he {t : ℝ} (ht : 0 ≤ t) : -c' * t / (b : ℝ) ≤ -c * t / (b : ℝ) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hcc) ht) hb.le
  have hg (s : TorusField N) (v : TorusSite N) : 0 ≤ envGrowth c' 1 ![v] (fun w => s w / 4) := by
    simp only [envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  have henv (s : TorusField N) (v : TorusSite N) := envGrowth_antitone_rate hcc (w := 1) (fun _ => by simp)
    (![v] : Fin 1 → TorusSite N) (fun w => s w / 4)
  constructor
  · intro s φ u v
    exact (h.size s φ u v).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (he (coercive_dist_nonneg ..))) hB)
  · intro s u v
    exact (h.error s u v).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (he (coercive_dist_nonneg ..))) hA)
        (henv s v) (hg s v) (mul_nonneg hA (exp_nonneg _))))
  · intro s x u v
    exact (h.fine s x u v).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (he (add_nonneg (coercive_dist_nonneg ..) (coercive_dist_nonneg ..)))) hA)
        (henv s v) (hg s v) (mul_nonneg hA (exp_nonneg _))))
  · intro s y u v
    have hh := add_le_add (he (coercive_dist_nonneg u (scaleSite b v)))
      (mul_le_mul_of_nonneg_right (neg_le_neg hcc) (coercive_dist_nonneg v y))
    exact (h.coarse s y u v).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by simpa only [sub_eq_add_neg, neg_mul] using hh)) hA)
        (henv s v) (hg s v) (mul_nonneg hA (exp_nonneg _))))

/-- The derivative bound at the coarse field in the native forms of
(e.transport). The conditional moments come from (ii) and (iii) of
the conditional-law proposition. -/
public theorem metric_link_derivative_step
    (hGrad : ConditionalExpectation.Gradient.Stmt) (hSmooth : TransferMatrix.SmoothInParameters.Stmt)
    (hV : HasBoundedHigherDerivs V) {cH : ℝ} (hcH : 0 < cH)
    (hH : ∀ s : TorusField N, HessianGE cH (conditionalPotential b V s))
    (hDens : ∀ s : TorusField N, HasGibbsDensity (conditionalPotential b V s))
    {r c A B D D₁ K c₀ ζ C A₀ : ℝ}
    (hr : 0 < r) (hc : 8 * r ≤ c) (hb : 64 ≤ (b : ℝ))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hD₁ : 0 ≤ D₁) (hK : 0 ≤ K)
    (hc₀ : 0 < c₀) (hcc : c ≤ c₀ / 2) (hC : 0 ≤ C) (hA₀ : 8 * C ≤ A₀) (haA : 2 ≤ A₀)
    (hsmall : A₀ * (b : ℝ) ^ (-ζ) * (exp (4 * c₀) * coerciveExpMass (c₀ / 2)) ≤ 1)
    (J₀ : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (Qnext : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hJ₀ : ∀ u v, |J₀ u v| ≤ (K / b) * exp (-c * torusDist u (scaleSite b v) / b))
    (hK' : K / b ≤ B) (hJp : MetricLinkProfiles J₀ J V c A B) (hJ : IsLink b V J)
    (hQ : ∃ K' a : ℝ, ∀ u v, ContDiff ℝ 1 (fun w => Q w u v) ∧
      ∀ φ, |Q φ u v| + ‖fderiv ℝ (fun w => Q w u v) φ‖ ≤ K' * exp (a * ‖φ‖))
    (hq : ∀ φ u v, |Q φ u v| ≤ D * envGrowth (r / 4) 1 ![u, v] φ)
    (hq₁ : ∀ φ x u v, |sitePartial x (fun w => Q w u v) φ| ≤
      D₁ * envGrowth r 1 ![x, u, v] (fun w => φ w / 2))
    (hEq : ∀ s y z, Qnext s y z = ((b : ℝ) ^ 2)⁻¹ *
      ∫ φ, ((J s φ)ᵀ * Q φ * J s φ) y z ∂conditionalLaw b V s)
    (s : TorusField N)
    (hmean : ∀ u : TorusSite (b * N), |∫ φ, φ u ∂conditionalLaw b V s| ≤
      1 + C * (b : ℝ) ^ (-ζ) * ∑ y, exp (-c₀ * torusDist u (scaleSite b y) / b) * |s y|)
    (hsub : ∀ (u : TorusSite (b * N)) (t : ℝ),
      Integrable (fun φ => exp (t * (φ u - ∫ w, w u ∂conditionalLaw b V s))) (conditionalLaw b V s) ∧
      ∫ φ, exp (t * (φ u - ∫ w, w u ∂conditionalLaw b V s)) ∂conditionalLaw b V s ≤ exp (C * t ^ 2))
    (y y₁ y₂ : TorusSite N) :
    let L₀ := 2 * exp (C / 4 + A₀ + 4 * c₀)
    let L₂ := √(2 * exp (4 * C + A₀ + 4 * c₀))
    let C₀ := (K ^ 3 * L₀ * coerciveExpMass (r / 2) ^ 4 * exp (16 * r)) / b * D₁
    let C₁ := (A * B ^ 2) * (D₁ * L₂) * (b : ℝ) ^ 4 *
      (coerciveExpMass (r / 2) ^ 4 * exp (32 * r)) * (2 * coerciveExpMass r ^ 2)
    let C₂ := (A * B) * (D * L₂) * (b : ℝ) ^ 4 *
      (coerciveExpMass (r / 4 / 2) ^ 3 * exp (48 * r)) *
      (1 + B * coerciveExpMass (c / (2 * b))) * (2 * coerciveExpMass r ^ 2)
    |sitePartial y (fun w => Qnext w y₁ y₂) s| ≤
      (C₀ + ((b : ℝ) ^ 2)⁻¹ * (3 * C₁ + 2 * C₂)) * envGrowth r 1 ![y, y₁, y₂] (fun w => s w / 2) := by
  let μ := conditionalLaw b V s
  let : IsProbabilityMeasure μ := (hDens s).isProbabilityMeasure
  have hcc' : 0 < c := (by positivity : 0 < 8 * r).trans_le hc
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hFull (s' φ u v) : |J s' φ u v| ≤ B := by
    refine (hJp.size s' φ u v).trans (mul_le_of_le_one_right hB (exp_le_one_iff.mpr ?_))
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hcc'.le) (coercive_dist_nonneg ..)) hb'.le
  have hJsmooth (u v) := (metric_link_smooth hSmooth hV hcH hH hDens hJ u v).1
  have hJs (u v) : ContDiff ℝ ∞ (fun φ => J s φ u v) :=
    (hJsmooth u v).comp (contDiff_const.prodMk contDiff_id)
  have hJt (φ u v) : ContDiff ℝ ∞ (fun t => J t φ u v) :=
    (hJsmooth u v).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨K', a, hQ'⟩ := hQ
  have hQa (u v) : ContDiff ℝ 1 (fun φ => Q φ u v) := (hQ' u v).1
  have hq₁m (x u v) : AEStronglyMeasurable (fun φ => sitePartial x (fun w => Q w u v) φ) μ :=
    ((hQa u v).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.aestronglyMeasurable
  let S := fun v : TorusSite N => envGrowth (2 * r) 1 ![v] (fun w => s w / 4)
  have hS (v) : 0 ≤ S v := by
    simp only [S, envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  have hEnv (v) : envGrowth c 1 ![v] (fun w => s w / 4) ≤ S v :=
    envGrowth_antitone_rate (by linarith only [hc, hr]) (fun _ => by simp) _ _
  have hE (u v) := metric_second_of_eighth (mul_nonneg (mul_nonneg hA (exp_nonneg _)) (hS v))
    ((hJp.error s u v).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hEnv v) (mul_nonneg hA (exp_nonneg _)))))
  have hF (x u v) : MemLp (fun φ => sitePartial x (fun w => J s w u v) φ) 2 μ ∧
      lpNorm (fun φ => sitePartial x (fun w => J s w u v) φ) 2 μ ≤
        A * exp (-c * torusDist u (scaleSite b v) / b) *
          (exp (-c * torusDist x (scaleSite b v) / b) * S v) := by
    refine metric_second_of_eighth (mul_nonneg (mul_nonneg hA (exp_nonneg _))
      (mul_nonneg (exp_nonneg _) (hS v))) ((hJp.fine s x u v).trans
        (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_add, add_div, exp_add]
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left (hEnv v)
      (mul_nonneg (mul_nonneg hA (exp_nonneg (-c * torusDist u (scaleSite b v) / b)))
        (exp_nonneg (-c * torusDist x (scaleSite b v) / b))))
  have hCo (y u v) : MemLp (fun φ => sitePartial y (fun t => J t φ u v) s) 2 μ ∧
      lpNorm (fun φ => sitePartial y (fun t => J t φ u v) s) 2 μ ≤
        A * exp (-c * torusDist u (scaleSite b v) / b) *
          (exp (-c * torusDist v y) * S v) := by
    refine metric_second_of_eighth (mul_nonneg (mul_nonneg hA (exp_nonneg _))
      (mul_nonneg (exp_nonneg _) (hS v))) ((hJp.coarse s y u v).trans
        (ENNReal.ofReal_le_ofReal ?_))
    rw [sub_eq_add_neg, exp_add]
    simpa only [mul_assoc, neg_mul] using (mul_le_mul_of_nonneg_left (hEnv v)
      (mul_nonneg (mul_nonneg hA (exp_nonneg (-c * torusDist u (scaleSite b v) / b)))
        (exp_nonneg (-c * torusDist v y))))
  obtain ⟨hm, hm₂⟩ := metric_conditional_site_profiles hc₀ hcc hC hA₀ haA hsmall
    μ s hmean hsub
  have hcalc := metric_transport_step_derivative hGrad hSmooth hV hcH hH hDens hJ hFull Q
    ⟨K', a, hQ'⟩ s y y₁ y₂
  have hEst := metric_derivative_one_step (μ := μ) hr hc hb hA hB hD hD₁ hK
    (by positivity) (sqrt_nonneg _) (sqrt_nonneg _) s J₀ J Q hJ₀ hK' (hJp.size s)
    (fun u v => (hJs u v).continuous.aestronglyMeasurable)
    (fun φ u v => (hJs u v).differentiable (by simp) φ)
    (fun φ u v => (hJt φ u v).differentiable (by simp) s)
    (fun φ u v => (hQa u v).differentiable (by norm_num) φ) hq hq₁ hq₁m
    hE hF hCo hm (hm₂ (1 / 2) (by constructor <;> norm_num))
    (fun u => by simpa only [one_mul] using hm₂ 1 (by constructor <;> norm_num) u) y y₁ y₂
  dsimp only at hcalc hEst ⊢
  have he (f : TorusField N → ℝ) : ((b : ℝ) ^ 2)⁻¹ * |(b : ℝ) ^ 2 * sitePartial y f s| =
      |sitePartial y f s| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hb'.ne'), one_mul]
  have hcalc' := congrArg (fun x : ℝ => ((b : ℝ) ^ 2)⁻¹ * |x|) hcalc.2.2.2.2
  simp only [he] at hcalc'
  simp_rw [hEq] at ⊢
  exact hcalc'.trans_le hEst.2

end Phi44.Proofs
