module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.Noise.WithInitialField
import Phi44Eps.Proofs.Foundations.Regularises.Averages
import Phi44Eps.Proofs.Foundations.Regularises.Form
import Phi44Eps.Proofs.Foundations.Regularises.Main
import Phi44Eps.Proofs.Foundations.Resolvent.Contraction
import Phi44Eps.Proofs.Foundations.Resolvent.Gradient
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The fourth moment of the gradient of the semigroup and of the resolvent

Paper `paper/phi44eps.tex`, lines 6596–6605, for a diffusion with `∂²U ≥ -θ (Bᵀ B)⁻¹`. The second bound of `DiffusionRegularises.Stmt` with `K = θ` gives at every time
`|B ∂P_t f|² ≤ (θ + 1/(2t)) P_t f²` (`sq_gradient_le`), without a distinction of the times before and after `θ⁻¹`. Since `P_t` is a contraction of `L²`, the norm of `|B ∂P_t f|` in `L⁴` is at most
`(θ + 1/(2t))^{1/2} ‖f‖_{L⁴}`. The average over `t` with the density `κe^{-κt}`, `κ ≤ θ`, is at most `3 θ^{1/2} ‖f‖_{L⁴}` (`resolvent_fourth`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs.SlowFourth

open Regularises

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ}

/-- The flow of the diffusion exists on some probability space. -/
private theorem exists_flow (hB : IsUnit B.det) (hU : IsGibbsEnergy U) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ) (Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ), IsProbabilityMeasure P ∧ IsDiffusionFlow B U W Φ P := by
  have hprob := hU.isProbabilityMeasure
  obtain ⟨Ω, mΩ, P, W, φ₀, hP, hdata⟩ := noiseWithInitialField X (gibbsMeasure U)
  have hex (ω : Ω) (u₀ : X → ℝ) : ∃ u : ℝ≥0 → X → ℝ, (∀ x, Continuous fun t => W x t ω) → u 0 = u₀ ∧ IsDiffusionPath B U (noisePath W ω) u := by
    by_cases h : ∀ x, Continuous fun t => W x t ω
    · obtain ⟨u, hu, -⟩ := (diffusionPathExistsUnique X B U hB hU.contDiff hU.semiconvex).2 (noisePath W ω) h u₀
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Φ hΦ using hex
  exact ⟨Ω, mΩ, P, W, Φ, hP, hdata.noise, (Reversible.ae_continuous_noise hdata.noise).mono fun ω hω u₀ => hΦ ω u₀ hω⟩

/-- `1 ≤ (θ + 1/(2t)) 2 ∫₀ᵗ e^{-2θa} da`. -/
private theorem one_le_time {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) : 1 ≤ (θ + (2 * t)⁻¹) * (2 * ∫ a in (0 : ℝ)..t, Real.exp (-2 * θ * a)) := by
  have hd (a : ℝ) : HasDerivAt (fun a => -(2 * θ)⁻¹ * Real.exp (-2 * θ * a)) (Real.exp (-2 * θ * a)) a := by
    have h1 : HasDerivAt (fun a : ℝ => -2 * θ * a) (-2 * θ) a := by simpa using (hasDerivAt_id a).const_mul (-2 * θ)
    refine (h1.exp.const_mul (-(2 * θ)⁻¹)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) ((by fun_prop : Continuous fun a => Real.exp (-2 * θ * a)).intervalIntegrable _ _)]
  have h2 : (1 + 2 * θ * t) * Real.exp (-2 * θ * t) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * θ * t)) (Real.exp_pos (-2 * θ * t)).le
    rw [← Real.exp_add, show 2 * θ * t + -2 * θ * t = 0 by ring, Real.exp_zero] at h3
    linarith only [h3]
  have e : (θ + (2 * t)⁻¹) * (2 * (-(2 * θ)⁻¹ * Real.exp (-2 * θ * t) - -(2 * θ)⁻¹ * Real.exp (-2 * θ * 0))) =
      1 + (1 - (1 + 2 * θ * t) * Real.exp (-2 * θ * t)) / (2 * θ * t) := by
    rw [mul_zero, Real.exp_zero]
    field_simp
    ring
  rw [e]
  have h4 : 0 ≤ (1 - (1 + 2 * θ * t) * Real.exp (-2 * θ * t)) / (2 * θ * t) := div_nonneg (sub_nonneg.2 h2) (by positivity)
  linarith only [h4]

omit [Fintype X] [DecidableEq X] in
/-- `‖F²‖_{L²} = ‖F‖_{L⁴}²`. -/
private theorem eLpNorm_sq {μ : Measure (X → ℝ)} {F : (X → ℝ) → ℝ} (hF : AEStronglyMeasurable F μ) : eLpNorm (fun u => F u ^ 2) 2 μ = eLpNorm F 4 μ ^ (2 : ℝ) := by
  have h := eLpNorm_norm_rpow (p := 2) F hF two_pos
  have e : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  rw [e] at h
  rw [← h]
  refine eLpNorm_congr_ae (ae_of_all _ fun u => ?_)
  simp

omit [DecidableEq X] in
private theorem growth_component {F : (X → ℝ) → X → ℝ} (hF : HasPolyGrowth F) (x : X) : HasPolyGrowth fun u => F u x := by
  obtain ⟨C, p, h⟩ := hF
  exact ⟨C, p, fun u => (norm_le_pi_norm (F u) x).trans (h u)⟩

/-- The gradient of `P_t f` in `L⁴` (line 6601). -/
private theorem semigroup_fourth (hB : IsUnit B.det) (hU : IsGibbsEnergy U) {θ : ℝ} (hθ : 0 < θ) (hK : HessianBoundedBelow (-θ • (Bᵀ * B)⁻¹) U) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f)
    (hf2 : MemLp f 2 (gibbsMeasure U)) {t : ℝ} (ht : 0 < t) :
    ∃ V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U), InFormDomain (gibbsMeasure U) (diffusionSemigroup B (gibbsMeasure U) t (hf2.toLp f)) V ∧
      eLpNorm (fun φ => √(normSq (B *ᵥ (V φ).ofLp))) 4 (gibbsMeasure U) ≤ ENNReal.ofReal √(θ + (2 * t)⁻¹) * eLpNorm f 4 (gibbsMeasure U) := by
  have hprob := hU.isProbabilityMeasure
  obtain ⟨Ω, _, P, W, Φ, hP, hΦ⟩ := exists_flow hB hU
  lift t to ℝ≥0 using ht.le
  let g := flowAverage Φ P t f
  have hg : IsPolyC1 g := isPolyC1_flowAverage hB hU hΦ hf t
  have hgf := (diffusionSemigroupOfDynamics X B U hB hU Ω P W).2 Φ hΦ f hf2 t
  have hg2 : MemLp g 2 (gibbsMeasure U) := memLp_gibbs hU hg.growth hg.contDiff.continuous
  have hG : MemLp (FormDomain.gradE g) 2 (gibbsMeasure U) := MemLp.of_eval_piLp fun x =>
    memLp_gibbs hU (growth_component hg.growth_gradient x) ((continuous_apply x).comp (continuous_spinGradient hg.contDiff))
  obtain ⟨h₁, h₂, h₃⟩ := FormDomain.hasFormGradient_of_locallyLipschitz (FormDomain.gibbsMeasure_ac U) hg.locallyLipschitz hg2 hG
  have e : h₁.toLp g = diffusionSemigroup B (gibbsMeasure U) t (hf2.toLp f) := Lp.ext (h₁.coeFn_toLp.trans (hgf.mono fun u hu => hu.2.symm))
  refine ⟨h₂.toLp _, e ▸ h₃, ?_⟩
  let c : ℝ := θ + (2 * (t : ℝ))⁻¹
  have hc : 0 < c := by positivity
  let H : (X → ℝ) → ℝ := fun u => √(gradForm B g g u)
  have hH : Continuous H := (continuous_gradForm B hg.contDiff hg.contDiff).sqrt
  have e1 : eLpNorm (fun φ => √(normSq (B *ᵥ ((h₂.toLp _ : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) φ).ofLp))) 4 (gibbsMeasure U) = eLpNorm H 4 (gibbsMeasure U) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [h₂.coeFn_toLp] with u hu
    rw [hu]
    simp only [H, gradForm, normSq, dotProduct, FormDomain.gradE, sq]
  -- the pointwise bound
  have hf' : IsPolyC1 fun u => f u ^ 2 := isPolyC1_sq hf
  have hq2 : MemLp (fun u => f u ^ 2) 2 (gibbsMeasure U) := memLp_gibbs hU hf'.growth hf'.contDiff.continuous
  have hpt (u : X → ℝ) : H u ^ 2 ≤ c * flowAverage Φ P t (fun u => f u ^ 2) u := by
    have h4 := (diffusionRegularises X B U θ hB hU hK Ω P W Φ hΦ f hf t u).2
    have h5 := gradForm_self_nonneg B g u
    rw [show H u ^ 2 = gradForm B g g u from Real.sq_sqrt h5]
    calc gradForm B g g u ≤ (c * (2 * ∫ a in (0 : ℝ)..t, Real.exp (-2 * θ * a))) * gradForm B g g u := le_mul_of_one_le_left h5 (one_le_time hθ ht)
      _ = c * (2 * (∫ a in (0 : ℝ)..t, Real.exp (-2 * θ * a)) * gradForm B g g u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc.le
  have hsq := (diffusionSemigroupOfDynamics X B U hB hU Ω P W).2 Φ hΦ _ hq2 t
  have h6 : eLpNorm (fun u => H u ^ 2) 2 (gibbsMeasure U) ≤ ENNReal.ofReal c * eLpNorm (fun u => f u ^ 2) 2 (gibbsMeasure U) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := diffusionSemigroup B (gibbsMeasure U) t (hq2.toLp _)) (c := c) (hH.pow 2).aestronglyMeasurable (hsq.mono fun u hu => ?_) 2).trans ?_
    · rw [hu.2, Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact (hpt u).trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hc.le)
    · refine mul_le_mul_right ?_ _
      exact (((semigroupContraction X B U hB hU.contDiff hprob (hq2.toLp _)).1 2 one_le_two).1 t t.2).trans_eq (eLpNorm_congr_ae hq2.coeFn_toLp)
  rw [eLpNorm_sq hH.aestronglyMeasurable, eLpNorm_sq hf.contDiff.continuous.aestronglyMeasurable] at h6
  rw [e1, ← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  refine h6.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.rpow_two, Real.sq_sqrt hc.le]

/-- The average of `θ^{1/2} + t^{-1/2}` with the density `κe^{-κt}`, `κ ≤ θ`. -/
private theorem time_average {κ θ : ℝ} (hκ : 0 < κ) (hκθ : κ ≤ θ) {A : ℝ} (hA : 0 ≤ A) :
    IntegrableOn (fun t : ℝ => κ * Real.exp (-κ * t) * ((√θ + √t⁻¹) * A)) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * ((√θ + √t⁻¹) * A) ≤ 3 * √θ * A := by
  have i1 : IntegrableOn (fun t : ℝ => Real.exp (-κ * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hκ
  have i2 : IntegrableOn (fun t : ℝ => t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1 / 2 - 1 : ℝ)) (by norm_num) one_pos hκ
    simpa only [Real.rpow_one, neg_mul] using h
  have e : ∀ t ∈ Ioi (0 : ℝ), κ * Real.exp (-κ * t) * ((√θ + √t⁻¹) * A) = κ * √θ * A * Real.exp (-κ * t) + κ * A * (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t))) := fun t ht => by
    have h1 : √t⁻¹ = t ^ (1 / 2 - 1 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow (le_of_lt ht), ← Real.rpow_neg (le_of_lt ht)]
      norm_num
    rw [h1, neg_mul]
    ring
  have i : IntegrableOn (fun t : ℝ => κ * √θ * A * Real.exp (-κ * t) + κ * A * (t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(κ * t)))) (Ioi 0) := (i1.const_mul _).add (i2.const_mul _)
  refine ⟨i.congr_fun (fun t ht => (e t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hκ, Real.Gamma_one_half_eq, integral_exp_mul_Ioi (neg_lt_zero.2 hκ), ← Real.sqrt_eq_rpow, mul_zero, Real.exp_zero]
  have h2 : √Real.pi ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by linarith only [Real.pi_le_four])
  have h3 : κ * √(1 / κ) = √κ := by
    rw [one_div, Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
  have h4 : √κ * √Real.pi ≤ √θ * 2 := mul_le_mul (Real.sqrt_le_sqrt hκθ) h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc κ * √θ * A * (-1 / -κ) + κ * A * (√(1 / κ) * √Real.pi) = (√θ + κ * √(1 / κ) * √Real.pi) * A := by
        field_simp
    _ ≤ (√θ + √θ * 2) * A := by
        rw [h3]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h4) hA
    _ = _ := by ring

private theorem sqrt_add_le_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- **The gradient of the resolvent in `L⁴`** (line 6605): `‖|B ∂F_*|‖_{L⁴} ≤ 3 θ^{1/2} ‖f‖_{L⁴}` for `F_* = κ(κ - 𝓛)⁻¹ f` and `κ ≤ θ`. -/
theorem resolvent_fourth (hB : IsUnit B.det) (hU : IsGibbsEnergy U) {θ : ℝ} (hθ : 0 < θ) (hK : HessianBoundedBelow (-θ • (Bᵀ * B)⁻¹) U) {κ : ℝ} (hκ : 0 < κ) (hκθ : κ ≤ θ)
    {μ : Measure (X → ℝ)} (hμ : μ = gibbsMeasure U) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (hf2 : MemLp f 2 μ) {A : ℝ} (hA : 0 ≤ A) (hfA : eLpNorm f 4 μ ≤ ENNReal.ofReal A)
    {V : Lp (EuclideanSpace ℝ X) 2 μ} (hV : InFormDomain μ (diffusionResolvent B μ κ (hf2.toLp f)) V) :
    eLpNorm (fun φ => √(normSq (B *ᵥ (V φ).ofLp))) 4 μ ≤ ENNReal.ofReal (3 * √θ * A) := by
  subst hμ
  obtain ⟨i, hi⟩ := time_average hκ hκθ hA
  refine (resolventGradientBound X B U hB hU.contDiff hU.isProbabilityMeasure (hf2.toLp f) κ 4 (fun t => (√θ + √t⁻¹) * A) hκ (by norm_num) (by simp)
    (fun t => by positivity) i ?_ V hV).trans (ENNReal.ofReal_le_ofReal hi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  obtain ⟨V', h1, h2⟩ := semigroup_fourth hB hU hθ hK hf hf2 ht0
  refine ⟨V', h1, h2.trans ?_⟩
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hfA
  refine (sqrt_add_le_sqrt θ (2 * t)⁻¹ hθ.le (by positivity)).trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  exact inv_anti₀ ht0 (by linarith only [ht0])

end Phi44Eps.Proofs.SlowFourth
