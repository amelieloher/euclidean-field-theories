module

public import Phi44.Proofs.S12.Metric.ConditionalGrowth
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional second moments with spatial weights

For the Cauchy–Schwarz step in paper line 3964 the fine growth
envelope is bounded in the conditional second norm, keeping the
kernel from each fine growth site to the coarse growth site.
-/

open Filter MeasureTheory Finset Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Recover both the second-norm bound and membership from an integrable
square with an upper bound on its integral. -/
public theorem metric_second_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun ω => (f ω) ^ 2) μ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∫ ω, (f ω) ^ 2 ∂μ ≤ K ^ 2) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ K := by
  refine ⟨(memLp_two_iff_integrable_sq hf).2 hi, ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← one_div, ← sqrt_eq_rpow, ← sqrt_sq hK]
  exact sqrt_le_sqrt h

/-- At a fine site, the conditional second norm of the exponential has
a coarse kernel at half the original rate and can use `φ'/4`. -/
public theorem metric_conditional_exp_abs_two {c ζ C A a : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hA : 4 * (2 * a) * C ≤ A) (haA : 2 * a ≤ A)
    (hsmall : A * (b : ℝ) ^ (-ζ) * (exp (4 * c) * coerciveExpMass (c / 2)) ≤ 1)
    (μ : Measure (TorusField (b * N))) (φ' : TorusField N)
    (hmean : ∀ u : TorusSite (b * N), |∫ x, x u ∂μ| ≤
      1 + C * (b : ℝ) ^ (-ζ) * ∑ y, exp (-c * torusDist u (scaleSite b y) / b) * |φ' y|)
    (hsub : ∀ (u : TorusSite (b * N)) (t : ℝ),
      Integrable (fun x => exp (t * (x u - ∫ w, w u ∂μ))) μ ∧
      ∫ x, exp (t * (x u - ∫ w, w u ∂μ)) ∂μ ≤ exp (C * t ^ 2))
    (u : TorusSite (b * N)) :
    MemLp (fun x => exp (a * |x u|)) 2 μ ∧
      lpNorm (fun x => exp (a * |x u|)) 2 μ ≤
        √(2 * exp (C * (2 * a) ^ 2 + A + 4 * c)) *
          ∑ y, exp (-(c / 2) * torusDist u (scaleSite b y) / b + |φ' y / 4|) := by
  obtain ⟨hI, hbound⟩ := metric_conditional_exp_abs hc (show 0 ≤ 2 * a by positivity)
    hA haA hsmall μ φ' hmean hsub u
  let D := 2 * exp (C * (2 * a) ^ 2 + A + 4 * c)
  let W := fun y : TorusSite N =>
    exp (-(c / 2) * torusDist u (scaleSite b y) / b + |φ' y / 4|)
  have he (x : TorusField (b * N)) : exp (a * |x u|) ^ 2 = exp ((2 * a) * |x u|) := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have hm : Continuous (fun x : TorusField (b * N) => exp (a * |x u|)) :=
    continuous_exp.comp (continuous_const.mul (continuous_apply u).abs)
  apply metric_second_norm hm.aestronglyMeasurable (by simpa only [he] using hI) (by positivity)
  simp_rw [he]
  refine hbound.trans ?_
  change D * ∑ y, exp (-c * torusDist u (scaleSite b y) / b + |φ' y / 4|) ≤
    (√D * ∑ y, W y) ^ 2
  rw [mul_pow, sq_sqrt (by dsimp [D]; positivity)]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
  refine (sum_le_sum fun y _ => ?_).trans (sum_sq_le_sq_sum_of_nonneg fun y _ => exp_nonneg _)
  dsimp only [W]
  rw [sq, ← exp_add]
  apply exp_le_exp.mpr
  linarith only [abs_nonneg (φ' y / 4),
    show -(c / 2) * torusDist u (scaleSite b y) / b * 2 =
      -c * torusDist u (scaleSite b y) / b by ring]

private theorem metric_conditional_weighted_lp_sum {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset I) (w d : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (F : I → Ω → ℝ) (hF : ∀ i ∈ s, MemLp (F i) 2 μ ∧ lpNorm (F i) 2 μ ≤ d i) :
    MemLp (fun ω => ∑ i ∈ s, w i * F i ω) 2 μ ∧
      lpNorm (fun ω => ∑ i ∈ s, w i * F i ω) 2 μ ≤ ∑ i ∈ s, w i * d i := by
  let G : I → Ω → ℝ := fun i => w i • F i
  have hG (i) (hi : i ∈ s) : MemLp (G i) 2 μ := (hF i hi).1.const_smul _
  have he : (fun ω => ∑ i ∈ s, w i * F i ω) = ∑ i ∈ s, G i := by
    funext ω
    simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine ⟨memLp_finsetSum' s hG, (lpNorm_sum_le hG (by norm_num)).trans ?_⟩
  refine sum_le_sum fun i hi => ?_
  change lpNorm (w i • F i) 2 μ ≤ w i * d i
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hF i hi).2 (hw i hi)

/-- Transfer the second moments of individual fine growth factors to
an envelope while retaining the site-dependent coarse bound. -/
public theorem metric_conditional_envelope_two {r a : ℝ} {k : ℕ}
    (xs : Fin k → TorusSite (b * N)) (μ : Measure (TorusField (b * N)))
    (d : TorusSite (b * N) → ℝ)
    (hsite : ∀ u, MemLp (fun φ => exp |a * φ u|) 2 μ ∧
      lpNorm (fun φ => exp |a * φ u|) 2 μ ≤ d u) :
    MemLp (fun φ => envGrowth r 1 xs (fun u => a * φ u)) 2 μ ∧
      lpNorm (fun φ => envGrowth r 1 xs (fun u => a * φ u)) 2 μ ≤
        ∑ x, exp (-r * ∑ i, torusDist x (xs i)) * ∑ u, exp (-r * torusDist x u) * d u := by
  let W := fun x : TorusSite (b * N) => exp (-r * ∑ i, torusDist x (xs i))
  let D := fun x u : TorusSite (b * N) => exp (-r * torusDist x u)
  let F := fun (u : TorusSite (b * N)) (φ : TorusField (b * N)) => exp |a * φ u|
  let G := fun x φ => ∑ u, D x u * F u φ
  have hG (x) := metric_conditional_weighted_lp_sum univ (D x) d
    (fun _ _ => exp_nonneg _) F (fun u _ => hsite u)
  have he (φ : TorusField (b * N)) :
      envGrowth r 1 xs (fun u => a * φ u) = ∑ x, W x * G x φ := by
    simp only [envGrowth, Pi.one_apply, one_mul, W, G, D, F, exp_add]
  simp_rw [he]
  exact metric_conditional_weighted_lp_sum univ W _ (fun _ _ => exp_nonneg _) G
    (fun x _ => hG x)

end Phi44.Proofs
