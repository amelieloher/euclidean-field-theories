module

public import Phi44.Proofs.S12.Metric.InductionInputs
public import Phi44.Proofs.S12.Metric.DerivativeInduction
public import Phi44.Proofs.S12.Metric.MeanAbsorption
public import Phi44.Proofs.S12.Metric.MeanJointDecay
import Phi44.Proofs.S12.Metric.LinkSmooth

/-!
# The one-step transfer induction

For a fixed step, combine the derivative calculation, the mean form
recursion and the preliminary entry decay. This gives all the
conclusions of (e.Qhyp), paper lines 3931–3939 and 3968–4015.
-/

open Filter MeasureTheory ProbabilityTheory Finset Matrix Real
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs

/-- Site estimates are used with the same constants on both levels. -/
@[expose] public noncomputable def metric_fine_cost (r E : ℝ) : ℝ :=
  2 * convexExpMass r * (1 + E * convexExpMass r * convexExpMass (r / 2))

/-- The factor in the stronger preliminary decay of paper line 4011. -/
@[expose] public noncomputable def metric_decay_cost (b r c B : ℝ) : ℝ :=
  3 * ((b ^ 2)⁻¹ * B ^ 2 * (coerciveExpMass (c / (2 * b)) * coerciveExpMass (r / 8)))

/-- The mean cost in terms of the uniform moment data. -/
@[expose] public noncomputable def metric_step_mean_cost
    (b r c A B E₁ E₂ E₃ E₄ D₀ D₁ kΓ kH kJ : ℝ) : ℝ :=
  let p := B * coerciveExpMass (c / b)
  let e := (A * (E₄ * coerciveExpMass c ^ 2)) * coerciveExpMass (c / b)
  let u := coerciveExpMass (r / 4)
  let w := metric_fine_cost r E₁ * (coerciveExpMass (r / 8) * (coerciveExpMass (r / 4) * E₂)) *
    coerciveExpMass (r / 8)
  let s := (convexExpMass r * D₁ + D₀) *
    (coerciveExpMass (r / 2) * (coerciveExpMass r * E₃)) * coerciveExpMass (r / 2)
  metric_mean_cost b p e u w s kΓ kH kJ (2 * (1 + 16 * b)) 1

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Propagate (e.Qhyp) using only data on the native sides. -/
public theorem metric_native_induction_step (hSchur : SchurTest.Stmt)
    (hGrad : ConditionalExpectation.Gradient.Stmt) (hSmooth : TransferMatrix.SmoothInParameters.Stmt)
    {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    {ν : Measure (TorusField (b * N))} [IsProbabilityMeasure ν]
    {V : TorusField (b * N) → ℝ} (hVm : Measurable V) (hV : HasBoundedHigherDerivs V)
    {cH r c A B D₀ D₁ K E₁ E₂ E₃ E₄ c₀ ζ C A₀ S kΓ kH kJ g g' a L : ℝ}
    (hcH : 0 < cH) (hr : 0 < r) (hc : 8 * r ≤ c) (hb : 64 ≤ (b : ℝ))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hS : 1 ≤ S)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hE₃ : 0 ≤ E₃) (hE₄ : 0 ≤ E₄)
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hg : 0 ≤ g) (ha : 0 ≤ a)
    (hc₀ : 0 < c₀) (hcc : c ≤ c₀ / 2)
    (hC : 0 ≤ C) (hA₀ : 8 * C ≤ A₀) (haA : 2 ≤ A₀)
    (hsmall : A₀ * (b : ℝ) ^ (-ζ) * (exp (4 * c₀) * coerciveExpMass (c₀ / 2)) ≤ 1)
    (hgauss : 8 * metric_gaussian_cost r K c₀ A₀ C ≤ b)
    (hKlarge : 16 * metric_derivative_cost b r c A B c₀ A₀ C ≤ S)
    (hgsmall : 4 * metric_derivative_cost b r c A B c₀ A₀ C * g ≤ 1)
    (hcoup : g ≤ 2 * g')
    (hformsmall : 1 + S ^ 3 * (a + g ^ 2) ≤ 2)
    (hfinesmall : metric_fine_cost r E₁ * (S ^ 2 * g) ≤ S)
    (hmeanlarge : metric_step_mean_cost b r c A B E₁ E₂ E₃ E₄ D₀ D₁ kΓ kH kJ ≤ S)
    (hdecaylarge : metric_decay_cost b r c B * (2 * (1 + 16 * (b : ℝ))) ≤ S)
    (hH : ∀ s : TorusField N, HessianGE cH (conditionalPotential b V s))
    (hDens : ∀ s, HasGibbsDensity (conditionalPotential b V s))
    (hν : (μ ⊗ₘ metric_conditionalKernel hVm).map Prod.snd = ν)
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (Jlink : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hLink : IsLink b V Jlink) (hP : MetricLinkProfiles J Jlink V c (A * g) B)
    (hJ : ∀ x y, |J x y| ≤ (K / b) * exp (-c * torusDist x (scaleSite b y) / b))
    (hK' : K / b ≤ B)
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (Qnext : TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ)
    (hEq : ∀ s y z, Qnext s y z = ((b : ℝ) ^ 2)⁻¹ *
      ∫ φ, ((Jlink s φ)ᵀ * Q φ * Jlink s φ) y z ∂conditionalLaw b V s)
    (hOld : TransferInduction ν Q b r S g a)
    (hQ : ∃ K' a : ℝ, ∀ u v, ContDiff ℝ 1 (fun w => Q w u v) ∧
      ∀ φ, |Q φ u v| + ‖fderiv ℝ (fun w => Q w u v) φ‖ ≤ K' * exp (a * ‖φ‖))
    (hQpos : ∀ φ, (Q φ).IsSymm ∧ FormLE 0 (Q φ))
    (hQnextpos : ∀ φ, (Qnext φ).IsSymm ∧ FormLE 0 (Qnext φ))
    (hExp : ∀ u : TorusSite (b * N), Integrable (fun φ => exp |φ u|) ν ∧
      ∫ φ, exp |φ u| ∂ν ≤ E₁)
    (hExp₂ : ∀ u : TorusSite (b * N), MemLp (fun φ => exp |φ u|) 2 ν ∧
      lpNorm (fun φ => exp |φ u|) 2 ν ≤ E₂)
    (hExp₃ : ∀ u : TorusSite (b * N), MemLp (fun φ => exp (2 * |φ u|)) 2 ν ∧
      lpNorm (fun φ => exp (2 * |φ u|)) 2 ν ≤ E₃)
    (hExp₄ : ∀ u : TorusSite N, MemLp (fun φ => exp |φ u / 4|) 2 μ ∧
      lpNorm (fun φ => exp |φ u / 4|) 2 μ ≤ E₄)
    (hmean : ∀ (s : TorusField N) (u : TorusSite (b * N)),
      |∫ φ, φ u ∂conditionalLaw b V s| ≤
      1 + C * (b : ℝ) ^ (-ζ) * ∑ y, exp (-c₀ * torusDist u (scaleSite b y) / b) * |s y|)
    (hsub : ∀ (s : TorusField N) (u : TorusSite (b * N)) (t : ℝ),
      Integrable (fun φ => exp (t * (φ u - ∫ w, w u ∂conditionalLaw b V s))) (conditionalLaw b V s) ∧
      ∫ φ, exp (t * (φ u - ∫ w, w u ∂conditionalLaw b V s)) ∂conditionalLaw b V s ≤ exp (C * t ^ 2))
    (P : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hzero : ∀ x y, |hessian V 0 x y - P x y| ≤ (D₀ * g) * env r 1 ![x, y])
    (hthird : ∀ φ xs, |derivEntry 3 V φ xs| ≤ (D₁ * g) * envGrowth r 1 xs φ)
    (hΓ₀ : 0 ≤ kΓ) (hH₀ : 0 ≤ kH) (hJ₀ : 0 ≤ kJ)
    (hCD : IsUnit (P + (blockAvg b N)ᵀ * blockAvg b N).det)
    (hJref : (P + (blockAvg b N)ᵀ * blockAvg b N) * J = (blockAvg b N)ᵀ)
    (hΓ : MetricBilinearBound (P + (blockAvg b N)ᵀ * blockAvg b N)⁻¹ kΓ)
    (hHmean : MetricBilinearBound (Matrix.of (fun x z => ∫ φ, hessian V φ x z ∂ν) - P) (kH * g ^ 2))
    (hJmean : MetricBilinearBound J kJ)
    (hL : 0 ≤ L) (hLb : 2 * L ≤ b)
    (hJJ : FormLE (((b : ℝ) ^ 2)⁻¹ • (Jᵀ * J)) (1 + L • (-laplacian N)))
    (hJL : FormLE (Jᵀ * (-laplacian (b * N)) * J) (L • (-laplacian N))) :
    TransferInduction μ Qnext b r S g' (a + g ^ 2) := by
  have hS₀ := zero_le_one.trans hS
  have hS' := zero_lt_one.trans_le hS
  have hQd (x y) : Differentiable ℝ (fun φ => Q φ x y) := by
    obtain ⟨_, _, h⟩ := hQ
    exact (h x y).1.differentiable (by norm_num)
  have hc' : 0 < c := (by positivity : 0 < 8 * r).trans_le hc
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hLm (x y) : Measurable (fun p : TorusField N × TorusField (b * N) => Jlink p.1 p.2 x y) :=
    (metric_link_smooth hSmooth hV hcH hH hDens hLink x y).1.continuous.measurable
  have hp (s) := (hDens s).isProbabilityMeasure
  have hSize := metric_induction_fine_size hr hS₀ hg hE₁ hfinesmall Q hOld hQd hExp
  have hNorm := metric_induction_mean_norm (Nat.cast_nonneg b)
    (show 1 + S ^ 3 * a ≤ 2 by
      exact le_trans (by nlinarith only [mul_nonneg (show 0 ≤ S ^ 3 by positivity) (sq_nonneg g)])
        hformsmall) Q hOld hQpos
  have hDer := metric_derivative_propagation hGrad hSmooth hV hcH hH hDens hr hc hb hA hB hK hS'
    hg hc₀ hcc hC hA₀ haA hsmall hgauss hKlarge hgsmall hcoup J Jlink Q Qnext hJ hK' hP
    hLink hQ hSize.1 hOld.partial_bound hEq hmean hsub
  have hJ' (x y) := (hJ x y).trans (mul_le_mul_of_nonneg_right hK' (exp_nonneg _))
  have hMean := metric_mean_step_of_profiles hSchur hGrad hVm hV hcH hr hc'
    (mul_nonneg hA hg) hB hS₀ hE₁ hE₂ hE₃ hE₄ (mul_nonneg hD₀ hg) (mul_nonneg hD₁ hg)
    hH hp hν J Jlink hLink hP hLm hJ' Q Qnext hEq hOld hQd hExp hExp₂ hExp₃ hExp₄ hg
    P hV.contDiff hzero hthird hΓ₀ (mul_nonneg hH₀ (sq_nonneg g)) hJ₀ (by positivity)
    hCD hJref hΓ hHmean hJmean hNorm
  have hDecay (x y) := (metric_joint_mean_entry_decay hVm hr (by linarith only [hc, hr])
    (by linarith only [hb]) hB (show 0 ≤ 3 * S by positivity) hp hν Q Qnext Jlink
    (fun x y => (hLm x y).aestronglyMeasurable) hP.size hSize.2 hEq x y).2
  have hDecay₀ : 0 ≤ metric_decay_cost b r c B := by
    have hc'' := (coerciveExpMass_pos (show 0 < c / (2 * (b : ℝ)) by positivity)).le
    have hr' := (coerciveExpMass_pos (show 0 < r / 8 by positivity)).le
    unfold metric_decay_cost
    positivity
  apply metric_induction_step (by linarith only [hb]) hS ha hL hLb hDecay₀ hdecaylarge
    hformsmall ν μ Q Qnext J hOld hJJ hJL hMean.1 hQnextpos hDer
  · intro v
    refine (hMean.2 v).trans ?_
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by simp only [dotProduct, ← sq]; positivity)
    have hc' := (coerciveExpMass_pos (div_pos hc' hb')).le
    have hcc' := (coerciveExpMass_pos (show 0 < c by positivity)).le
    have hr₂ := (coerciveExpMass_pos (show 0 < r / 2 by positivity)).le
    have hr₄ := (coerciveExpMass_pos (show 0 < r / 4 by positivity)).le
    have hr₈ := (coerciveExpMass_pos (show 0 < r / 8 by positivity)).le
    have hr₀ := (coerciveExpMass_pos hr).le
    have hv₀ := (convexExpMass_pos hr).le
    have hv₂ := (convexExpMass_pos (half_pos hr)).le
    have hh := metric_mean_cost_le (b := (b : ℝ)) (g := g)
      (by positivity : 0 ≤ B * coerciveExpMass (c / b))
      (by positivity : 0 ≤ (A * (E₄ * coerciveExpMass c ^ 2)) * coerciveExpMass (c / b))
      hr₄
      (by unfold metric_fine_cost; positivity : 0 ≤ metric_fine_cost r E₁ *
        (coerciveExpMass (r / 8) * (coerciveExpMass (r / 4) * E₂)) * coerciveExpMass (r / 8))
      (by positivity : 0 ≤ (convexExpMass r * D₁ + D₀) *
        (coerciveExpMass (r / 2) * (coerciveExpMass r * E₃)) * coerciveExpMass (r / 2))
      hΓ₀ hH₀ hJ₀ (by positivity : 0 ≤ 2 * (1 + 16 * (b : ℝ))) hS hmeanlarge
    refine le_trans (le_of_eq ?_) hh
    unfold metric_fine_cost
    ring
  · intro x y
    refine (hDecay x y).trans_eq ?_
    unfold metric_decay_cost
    ring

end Phi44.Proofs
