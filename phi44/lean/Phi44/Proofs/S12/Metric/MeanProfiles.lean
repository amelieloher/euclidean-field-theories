module

public import Phi44.Proofs.S12.Metric.ConditionalMeanStep
public import Phi44.Proofs.S12.Metric.LinkDerivativeStep
public import Phi44.Proofs.S12.Metric.MeanMarginalInputs
public import Phi44.Proofs.S12.Metric.KernelMass
import all Phi44.Proofs.S12.Metric.JointLaw

/-!
# Exponential majorants in the conditional mean step

The five majorants in (e.meanstep) come from the link profiles, the
induction state and the fine marginal. This implements the Schur
estimates of paper lines 3980–3990.
-/

open Filter MeasureTheory ProbabilityTheory Finset Matrix Real
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- A same-level exponential kernel with its row and column bound. -/
public theorem metric_square_schur {n : ℕ} [NeZero n] {r a : ℝ} (hr : 0 < r)
    (ha : 0 ≤ a) : MetricSchurBound
      (Matrix.of fun x y : TorusSite n => a * exp (-r * torusDist x y))
      (a * coerciveExpMass r) := by
  refine ⟨mul_nonneg ha (coerciveExpMass_pos hr).le, fun _ _ => mul_nonneg ha (exp_nonneg _),
    fun x => ?_, fun y => ?_⟩
  · simp only [Matrix.of_apply, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (coercive_sum_exp _ hr x) ha
  · simp only [Matrix.of_apply, ← mul_sum]
    simp_rw [coercive_dist_comm _ y]
    exact mul_le_mul_of_nonneg_left (coercive_sum_exp _ hr y) ha

/-- The rectangular exponential kernel controlling the link
and the joint second norm of its error. -/
public theorem metric_rectangular_schur {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    MetricSchurBound (Matrix.of fun (x : TorusSite (b * N)) (y : TorusSite N) =>
      a * exp (-r * torusDist x (scaleSite b y))) (a * coerciveExpMass r) :=
  ⟨mul_nonneg ha (coerciveExpMass_pos hr).le, fun _ _ => mul_nonneg ha (exp_nonneg _),
    (metric_link_kernel_mass hr ha).1, (metric_link_kernel_mass hr ha).2⟩

/-- Run the mean step with the localized joint profiles. The constant
exhibits the powers of the old derivative amplitude and link error. -/
public theorem metric_mean_step_of_profiles (hSchur : SchurTest.Stmt)
    (hGrad : ConditionalExpectation.Gradient.Stmt)
    {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    {ν : Measure (TorusField (b * N))} [IsProbabilityMeasure ν]
    {V : TorusField (b * N) → ℝ} (hVm : Measurable V) (hV : HasBoundedHigherDerivs V)
    {cH r c A B D K E₁ E₂ E₃ E₄ D₀ D₁ a kΓ kH kJ kQ : ℝ}
    (hcH : 0 < cH) (hr : 0 < r) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hE₃ : 0 ≤ E₃) (hE₄ : 0 ≤ E₄)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hH : ∀ s : TorusField N, HessianGE cH (conditionalPotential b V s))
    (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw b V s))
    (hν : (μ ⊗ₘ metric_conditionalKernel hVm).map Prod.snd = ν)
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (L : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hL : IsLink b V L) (hP : MetricLinkProfiles J L V c A B)
    (hLm : ∀ x y, Measurable (fun p : TorusField N × TorusField (b * N) => L p.1 p.2 x y))
    (hJ : ∀ x y, |J x y| ≤ B * exp (-c * torusDist x (scaleSite b y) / b))
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (Qnext : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hEq : ∀ s y z, Qnext s y z = ((b : ℝ) ^ 2)⁻¹ *
      ∫ φ, ((L s φ)ᵀ * Q φ * L s φ) y z ∂conditionalLaw b V s)
    (hOld : TransferInduction ν Q b r K a D)
    (hQ : ∀ x z, Differentiable ℝ (fun φ => Q φ x z))
    (hExp : ∀ u : TorusSite (b * N), Integrable (fun φ => exp |φ u|) ν ∧
      ∫ φ, exp |φ u| ∂ν ≤ E₁)
    (hExp₂ : ∀ u : TorusSite (b * N), MemLp (fun φ => exp |φ u|) 2 ν ∧
      lpNorm (fun φ => exp |φ u|) 2 ν ≤ E₂)
    (hExp₃ : ∀ u : TorusSite (b * N), MemLp (fun φ => exp (2 * |φ u|)) 2 ν ∧
      lpNorm (fun φ => exp (2 * |φ u|)) 2 ν ≤ E₃)
    (hExp₄ : ∀ u : TorusSite N, MemLp (fun φ => exp |φ u / 4|) 2 μ ∧
      lpNorm (fun φ => exp |φ u / 4|) 2 μ ≤ E₄)
    (ha : 0 ≤ a)
    (C : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hVsmooth : ContDiff ℝ ∞ V)
    (hzero : ∀ x y, |hessian V 0 x y - C x y| ≤ D₀ * env r 1 ![x, y])
    (hthird : ∀ φ xs, |derivEntry 3 V φ xs| ≤ D₁ * envGrowth r 1 xs φ)
    (hΓ₀ : 0 ≤ kΓ) (hH₀ : 0 ≤ kH) (hJ₀ : 0 ≤ kJ) (hQ₀ : 0 ≤ kQ)
    (hCD : IsUnit (C + (blockAvg b N)ᵀ * blockAvg b N).det)
    (hJref : (C + (blockAvg b N)ᵀ * blockAvg b N) * J = (blockAvg b N)ᵀ)
    (hΓ : MetricBilinearBound (C + (blockAvg b N)ᵀ * blockAvg b N)⁻¹ kΓ)
    (hHmean : MetricBilinearBound (Matrix.of (fun x z => ∫ φ, hessian V φ x z ∂ν) - C) kH)
    (hJmean : MetricBilinearBound J kJ) (hQmean : MetricBilinearBound (metric_mean_form ν Q) kQ) :
    let p := B * coerciveExpMass (c / b)
    let e := (A * (E₄ * coerciveExpMass c ^ 2)) * coerciveExpMass (c / b)
    let u := K * coerciveExpMass (r / 4)
    let w := ((2 * convexExpMass r * (1 + E₁ * convexExpMass r * convexExpMass (r / 2))) *
      (K ^ 2 * a) * (coerciveExpMass (r / 8) * (coerciveExpMass (r / 4) * E₂))) *
      coerciveExpMass (r / 8)
    let s := ((convexExpMass r * D₁ + D₀) *
      (coerciveExpMass (r / 2) * (coerciveExpMass r * E₃))) * coerciveExpMass (r / 2)
    (∀ y z, Integrable (fun φ => Qnext φ y z) μ) ∧
      FormLE (metric_mean_form μ Qnext - ((b : ℝ) ^ 2)⁻¹ • (Jᵀ * metric_mean_form ν Q * J))
      ((((b : ℝ) ^ 2)⁻¹ *
        (2 * kJ * kQ * (kΓ * (kH * kJ + s * e)) + (e ^ 2 * u + 2 * p * w * e))) • 1) := by
  intro p e u w s
  let Lerr := A * (E₄ * coerciveExpMass c ^ 2)
  let Qerr := (2 * convexExpMass r * (1 + E₁ * convexExpMass r * convexExpMass (r / 2))) *
    (K ^ 2 * a) * (coerciveExpMass (r / 8) * (coerciveExpMass (r / 4) * E₂))
  let Herr := (convexExpMass r * D₁ + D₀) * (coerciveExpMass (r / 2) * (coerciveExpMass r * E₃))
  have hc' : 0 < c / (b : ℝ) := div_pos hc (Nat.cast_pos.mpr (NeZero.pos _))
  have hLerr : 0 ≤ Lerr := by
    dsimp only [Lerr]
    positivity
  have hQerr : 0 ≤ Qerr := by
    have h₁ := (convexExpMass_pos hr).le
    have h₂ := (convexExpMass_pos (half_pos hr)).le
    have h₃ := (coerciveExpMass_pos (show 0 < r / 8 by positivity)).le
    have h₄ := (coerciveExpMass_pos (show 0 < r / 4 by positivity)).le
    dsimp only [Qerr]
    positivity
  have hHerr : 0 ≤ Herr := by
    have h₁ := (convexExpMass_pos hr).le
    have h₂ := (coerciveExpMass_pos hr).le
    have h₃ := (coerciveExpMass_pos (half_pos hr)).le
    dsimp only [Herr]
    positivity
  have hrate (x : TorusSite (b * N)) (y : TorusSite N) :
      -c * torusDist x (scaleSite b y) / (b : ℝ) = -(c / (b : ℝ)) * torusDist x (scaleSite b y) := by
    ring
  let : IsMarkovKernel (metric_conditionalKernel (b := b) (N := N) hVm) :=
    metric_conditionalKernel_markov hVm hprob
  apply metric_conditional_mean_step hSchur hGrad hVm hV hcH hH hprob J L hL Q Qnext C hEq ν hν
    hOld.integrable _ _ _ _ _ (metric_rectangular_schur hc' hB) (metric_rectangular_schur hc' hLerr)
    (metric_square_schur (by positivity : 0 < r / 4) hK)
    (metric_square_schur (by positivity : 0 < r / 8) hQerr)
    (metric_square_schur (half_pos hr) hHerr)
    hΓ₀ hH₀ hJ₀ hQ₀ hCD hJref hΓ hHmean hJmean hQmean
  · intro x y
    simpa only [Matrix.of_apply, hrate] using hJ x y
  · intro x y t φ
    simpa only [Matrix.of_apply, hrate] using hP.size t φ x y
  · exact hOld.mean_decay
  · intro x y
    have he := metric_joint_link_error (μ := μ) (κ := metric_conditionalKernel hVm) hc hA hE₄
      (fun p => L p.1 p.2 x y - J x y) ((hLm x y).sub measurable_const) x y hExp₄
      (fun φ => by
        change eLpNorm _ 8 (conditionalLaw b V φ) ≤ _
        exact hP.error φ x y)
    simpa only [Matrix.of_apply, hrate] using he
  · exact metric_joint_form_fluctuation hr hK (mul_nonneg (sq_nonneg K) ha) hE₁ hE₂
      Q hQ hOld.partial_bound hExp hExp₂ measurable_snd hν
  · exact metric_joint_hessian_fluctuation hr hD₁ hD₀ hE₃ hVsmooth C hzero hthird hExp₃ measurable_snd hν

end Phi44.Proofs
