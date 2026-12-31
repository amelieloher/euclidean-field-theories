module

public import Phi44Eps.Proofs.S9.Size.Family
public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S9.Size.Joint
import Phi44Eps.Proofs.S9.Size.Law
import Phi44Eps.Proofs.S9.Size.Quadratic
import Phi44Eps.Proofs.S9.Size.Supremum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The fluctuation of an observation

Paper `paper/phi44eps.tex`, e.src.fluct (line 3043) with its proof (3048–3062): for an observation `H = h + D φ + ζ` with a field `φ` whose exponential moments are bounded as in Lemma 5.5(iv), `H - E'[H]` has the law of `K_{r/2} f`, and
`E'[exp(t f(z))] ≤ exp(C t² r^{-3-α})` (`hasSmoothFluctuation_of`). The mean is `E'[H] = h + D m` with `m = E'[φ]`. The kernels are mixtures of the heat kernels of a group of sites, with a measure of mass at most `C r^{-α}`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

variable {X : Type} [AddCommGroup X] [Countable X] {p : ℝ → X → ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

omit [AddCommGroup X] [Countable X] in
/-- The exponential moments of finite sums of `φ - m`. -/
private theorem exp_fluct {μ μ₀ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hsub : SubgaussianBy μ μ₀) {φ : Ω → X → ℝ} (hφ : Measurable φ) (hlaw : P.map φ = μ) (s : Finset X) (f : X → ℝ) :
    Integrable (fun ω => Real.exp (∑ y ∈ s, f y * (φ ω y - fieldMean μ y))) P ∧
      ∫ ω, Real.exp (∑ y ∈ s, f y * (φ ω y - fieldMean μ y)) ∂P ≤ Real.exp (absQuadratic μ₀ s f / 2) := by
  have hm : Measurable fun v : X → ℝ => Real.exp (∑ y ∈ s, f y * (v y - fieldMean μ y)) := by fun_prop
  have hi : Integrable (fun v : X → ℝ => Real.exp (∑ y ∈ s, f y * (v y - fieldMean μ y))) μ := by
    let c : ℝ := ∑ y ∈ s, |f y|
    refine ((hμ.2 s c).const_mul (Real.exp (∑ y ∈ s, |f y * fieldMean μ y|))).mono' hm.aestronglyMeasurable (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => ?_
    have h1 : |f y| ≤ c := Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) hy
    have h2 : f y * v y ≤ c * |v y| := (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)))
    have h3 := neg_abs_le (f y * fieldMean μ y)
    rw [mul_sub]
    linarith
  subst hlaw
  refine ⟨hi.comp_measurable hφ, ?_⟩
  have h := hsub s f
  rwa [integral_map hφ.aemeasurable hm.aestronglyMeasurable] at h

/-- **The fluctuation of an observation** (e.src.fluct, line 3043), and the mean. -/
theorem hasSmoothFluctuation_of [IsProbabilityMeasure P] {ε r : ℝ} (hr : 0 < r) (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, r ^ 2 ≤ t) {Bκ B B₂ : ℝ} (hB : 0 ≤ B) (hB₂ : 0 ≤ B₂)
    (hκm : κ.real Set.univ ≤ Bκ * r ^ (-alphaExp ε)) (hdiag : ∀ t, r ^ 2 / 2 ≤ t → p t 0 ≤ B * (r ^ 3)⁻¹) {G : X → ℝ} (hG : ∀ x, 0 ≤ G x)
    (hball : ∀ τ, r ^ 2 ≤ τ → ∑' x, ENNReal.ofReal (p τ x) * ENNReal.ofReal (G x) ≤ ENNReal.ofReal (B₂ * r ^ (alphaExp ε - 3)))
    {μ μ₀ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hsub : SubgaussianBy μ μ₀) (hpair : ∀ x y, pairMoment μ₀ x y ≤ G (x - y)) {φ : Ω → X → ℝ} (hφ : Measurable φ) (hlaw : P.map φ = μ)
    {ζ : Ω → X → ℝ} (hζ : Measurable ζ) (hind : IndepFun φ ζ P) (gζ : IsGaussianProcess (fun x ω => ζ ω x) P) (h0 : ∀ x, ∫ ω, ζ ω x ∂P = 0)
    (hc : ∀ x y, cov[fun ω => ζ ω x, fun ω => ζ ω y; P] = mix κ p 0 (x - y)) {h : X → ℝ} (hm : ∀ x, Summable fun y => mix κ p 0 (x - y) * fieldMean μ y)
    {H : Ω → X → ℝ} (hH : ∀ ω x, H ω x = h x + ∑' y, mix κ p 0 (x - y) * φ ω y + ζ ω x) :
    HasSmoothFluctuation ε (Bκ ^ 2 * B₂ / 2 + B * Bκ / 2) r (fun x z => p (r ^ 2 / 4) (x - z)) H P ∧
      ∀ x, ∫ ω, H ω x ∂P = h x + ∑' y, mix κ p 0 (x - y) * fieldMean μ y := by
  have ha : 0 ≤ r ^ 2 := sq_nonneg r
  have hκ0 : 0 ≤ κ.real Set.univ := measureReal_nonneg
  let u : Ω → X → ℝ := fun ω y => φ ω y - fieldMean μ y
  have mu : Measurable u := Measurable.of_eval fun y => ((measurable_pi_apply y).comp hφ).sub_const _
  have hindu : IndepFun u ζ P := hind.comp (φ := fun v : X → ℝ => fun y => v y - fieldMean μ y) (ψ := id) (by fun_prop) measurable_id
  -- first moments
  have hA (y : X) : ∫⁻ ω, ENNReal.ofReal |u ω y| ∂P ≤ ENNReal.ofReal (2 * Nat.factorial 1 * Real.exp (G 0 / 2)) := by
    have h1 := exp_fluct hμ hsub hφ hlaw {y} fun _ => 1
    have h2 := exp_fluct hμ hsub hφ hlaw {y} fun _ => -1
    have h3 : Real.exp (pairMoment μ₀ y y / 2) ≤ Real.exp (G 0 / 2) := Real.exp_le_exp.2 (by have := hpair y y; rw [sub_self] at this; linarith)
    simp only [Finset.sum_singleton, absQuadratic, abs_neg, abs_one, one_mul, mul_one] at h1 h2
    simp only [neg_mul, one_mul] at h2
    have h4 := lintegral_abs_pow_le h1.1 h2.1 (h1.2.trans h3) (h2.2.trans h3) 1
    simpa only [pow_one] using h4
  -- the exponential moments of `D' u`
  have hexp (t : ℝ) (z : X) (s : Finset X) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ y ∈ s, mix κ p (r ^ 2 / 4) (z - y) * u ω y)) ∂P ≤
      ENNReal.ofReal (Real.exp (κ.real Set.univ ^ 2 * (B₂ * r ^ (alphaExp ε - 3)) / 2 * t ^ 2)) := by
    obtain ⟨h1, h2⟩ := exp_fluct hμ hsub hφ hlaw s fun y => t * mix κ p (r ^ 2 / 4) (z - y)
    have e1 (ω : Ω) : t * ∑ y ∈ s, mix κ p (r ^ 2 / 4) (z - y) * u ω y = ∑ y ∈ s, t * mix κ p (r ^ 2 / 4) (z - y) * (φ ω y - fieldMean μ y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
    simp only [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun ω => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal (h2.trans (Real.exp_le_exp.2 ?_))
    have hD (x : X) : 0 ≤ mix κ p (r ^ 2 / 4) x := mix_nonneg hp hκ (by linarith) x
    have h3 := sum_quadratic_le hp hκ ha hG (by positivity) hball z s
    have h4 : absQuadratic μ₀ s (fun y => t * mix κ p (r ^ 2 / 4) (z - y)) ≤
        t ^ 2 * ∑ y ∈ s, ∑ y' ∈ s, mix κ p (r ^ 2 / 4) (z - y) * G (y - y') * mix κ p (r ^ 2 / 4) (z - y') := by
      unfold absQuadratic
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y' _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hD _), abs_of_nonneg (hD _), ← sq_abs t]
      have h5 := mul_le_mul_of_nonneg_left (hpair y y') (mul_nonneg (sq_nonneg |t|) (mul_nonneg (hD (z - y)) (hD (z - y'))))
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    linarith
  obtain ⟨ν, hν, hν1, hν2, hν3⟩ := exists_smooth_law hp hκ ha mu hζ hindu gζ h0 hc ENNReal.ofReal_ne_top hA hexp
  -- the means
  have hD0 (x : X) : 0 ≤ mix κ p 0 x := mix_nonneg hp hκ ha x
  have hDs (x : X) : Summable fun y => mix κ p 0 (x - y) := (Equiv.subLeft x).summable_iff.2 (hasSum_mix hp hκ ha).summable
  have iu (y : X) : Integrable (fun ω => u ω y) P := by
    refine ⟨((measurable_pi_apply y).comp mu).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact (hA y).trans_lt ENNReal.ofReal_lt_top
  have u0 (y : X) : ∫ ω, u ω y ∂P = 0 := by
    have hiφ : Integrable (fun ω => φ ω y) P := ((iu y).add (integrable_const (fieldMean μ y))).congr (.of_forall fun ω => sub_add_cancel _ _)
    simp only [u]
    rw [integral_sub hiφ (integrable_const _), integral_const, probReal_univ, one_smul, sub_eq_zero, fieldMean, ← hlaw]
    exact (integral_map hφ.aemeasurable (measurable_pi_apply y).aestronglyMeasurable).symm
  have hnorm (x y : X) : ∫ ω, ‖mix κ p 0 (x - y) * u ω y‖ ∂P ≤ mix κ p 0 (x - y) * (2 * Nat.factorial 1 * Real.exp (G 0 / 2)) := by
    simp only [norm_mul, Real.norm_of_nonneg (hD0 _)]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hD0 _)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal (iu y).norm (.of_forall fun _ => norm_nonneg _)]
    exact hA y
  have hns (x : X) : Summable fun y => ∫ ω, ‖mix κ p 0 (x - y) * u ω y‖ ∂P :=
    Summable.of_nonneg_of_le (fun y => integral_nonneg fun ω => norm_nonneg _) (hnorm x) ((hDs x).mul_right _)
  have hsum := ae_summable_conv hD0 (hasSum_mix hp hκ ha).summable mu ENNReal.ofReal_ne_top hA
  have iDu (x : X) : Integrable (fun ω => ∑' y, mix κ p 0 (x - y) * u ω y) P := by
    have m1 : Measurable fun ω => ∑' y, mix κ p 0 (x - y) * u ω y := Measurable.tsum fun y => ((measurable_pi_apply y).comp mu).const_mul _
    refine ⟨m1.aestronglyMeasurable, ?_⟩
    have h2 : ∫⁻ ω, ∑' y, ENNReal.ofReal (mix κ p 0 (x - y)) * ENNReal.ofReal |u ω y| ∂P < ⊤ := by
      have m2 (y : X) : Measurable fun ω => ENNReal.ofReal |u ω y| := (continuous_abs.measurable.comp ((measurable_pi_apply y).comp mu)).ennreal_ofReal
      rw [lintegral_tsum fun y => ((m2 y).const_mul _).aemeasurable]
      refine (ENNReal.tsum_le_tsum fun y => (lintegral_const_mul _ (m2 y)).trans_le (mul_le_mul_right (hA y) _)).trans_lt ?_
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top (hDs x).tsum_ofReal_lt_top ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) h2
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hD0 _), ENNReal.ofReal_mul (hD0 _)]
  have Du0 (x : X) : ∫ ω, ∑' y, mix κ p 0 (x - y) * u ω y ∂P = 0 := by
    rw [← integral_tsum_of_summable_integral_norm (fun y => (iu y).const_mul _) (hns x)]
    simp only [integral_const_mul, u0, mul_zero, tsum_zero]
  have iζ (x : X) : Integrable (fun ω => ζ ω x) P := (gζ.hasGaussianLaw_eval x).memLp_two.integrable one_le_two
  have hHe : ∀ᵐ ω ∂P, ∀ x, H ω x = h x + ∑' y, mix κ p 0 (x - y) * fieldMean μ y + (∑' y, mix κ p 0 (x - y) * u ω y + ζ ω x) := hsum.mono fun ω hω x => by
    have h1 := (hω x).tsum_add (hm x)
    have h2 (y : X) : mix κ p 0 (x - y) * u ω y + mix κ p 0 (x - y) * fieldMean μ y = mix κ p 0 (x - y) * φ ω y := by simp only [u]; ring
    simp only [h2] at h1
    rw [hH, h1]
    ring
  have iY (x : X) : Integrable (fun ω => ∑' y, mix κ p 0 (x - y) * u ω y + ζ ω x) P := (iDu x).add (iζ x)
  have hmean (x : X) : ∫ ω, H ω x ∂P = h x + ∑' y, mix κ p 0 (x - y) * fieldMean μ y := by
    rw [integral_congr_ae (hHe.mono fun ω hω => hω x), integral_add (integrable_const _) (iY x), integral_add (iDu x) (iζ x), Du0, h0, integral_const, probReal_univ, one_smul]
    ring
  refine ⟨⟨fun x => ((integrable_const _).add (iY x)).congr (hHe.mono fun ω hω => (hω x).symm), ν, hν, fun t z => ⟨(hν1 t z).1, (hν1 t z).2.trans (Real.exp_le_exp.2 ?_)⟩, hν2, ?_⟩, hmean⟩
  · -- the constant
    have h1 : mix κ p (r ^ 2 / 2) 0 ≤ B * (r ^ 3)⁻¹ * κ.real Set.univ := by
      have h2 := integral_mono_ae (integrable_mix hp hκ (by linarith) 0) (integrable_const (B * (r ^ 3)⁻¹)) (hκ.mono fun t ht => hdiag (t - r ^ 2 / 2) (by linarith))
      rwa [integral_const, smul_eq_mul, mul_comm (κ.real Set.univ)] at h2
    have e1 : r ^ (-alphaExp ε) * r ^ (-alphaExp ε) * r ^ (alphaExp ε - 3) = r ^ (-3 - alphaExp ε) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    have e2 : (r ^ 3)⁻¹ * r ^ (-alphaExp ε) = r ^ (-3 - alphaExp ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
      congr 1
    have h3 : κ.real Set.univ ^ 2 ≤ (Bκ * r ^ (-alphaExp ε)) ^ 2 := pow_le_pow_left₀ hκ0 hκm 2
    have h4 : κ.real Set.univ ^ 2 * (B₂ * r ^ (alphaExp ε - 3)) ≤ Bκ ^ 2 * B₂ * r ^ (-3 - alphaExp ε) := by
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
      rw [← e1]
      ring
    have h5 : mix κ p (r ^ 2 / 2) 0 ≤ B * Bκ * r ^ (-3 - alphaExp ε) := by
      refine h1.trans ((mul_le_mul_of_nonneg_left hκm (by positivity)).trans_eq ?_)
      rw [← e2]
      ring
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (sq_nonneg t)
    linarith
  · have h1 : P.map (fun ω x => H ω x - ∫ ω', H ω' x ∂P) = P.map fun ω x => ∑' y, mix κ p 0 (x - y) * u ω y + ζ ω x := by
      refine Measure.map_congr (hHe.mono fun ω hω => funext fun x => ?_)
      simp only [hmean, hω x]
      ring
    rw [h1, hν3]

end Phi44Eps.Proofs.ObsSize
