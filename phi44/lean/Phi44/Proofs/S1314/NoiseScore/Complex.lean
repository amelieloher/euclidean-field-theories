module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Phi44.Proofs.S1314.NoiseScore.Estimate

/-! The squared gradient bound for a complex test follows by applying the
real directional bound to its two components. -/

open MeasureTheory ProbabilityTheory Matrix

namespace Phi44.Proofs.NoiseScore

private theorem noiseScore_sum_sq {X : Type*} [Fintype X] [DecidableEq X]
    (D : (X → ℝ) →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ v, D v ^ 2 ≤ c * ∑ x, v x ^ 2) (hc : 0 ≤ c) :
    ∑ x, D (Pi.single x 1) ^ 2 ≤ c := by
  let v (x : X) := D (Pi.single x 1)
  have he : D v = ∑ x, v x ^ 2 := by
    have hv : (∑ x, Pi.single x (v x)) = v := by
      ext x
      simp [Pi.single_apply]
    conv_lhs => rw [← hv]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [show Pi.single x (v x) = v x • Pi.single x (1 : ℝ) by
        ext y
        by_cases h : y = x <;> simp [h],
      map_smul, smul_eq_mul, pow_two]
  have hh := h v
  rw [he, pow_two] at hh
  by_cases hp : 0 < ∑ x, v x ^ 2
  · exact le_of_mul_le_mul_right hh hp
  · exact (le_of_not_gt hp).trans hc

/-- The counting-measure gradient estimate after a linear mean map. -/
public theorem complex_shift_bound {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (S : Matrix Y Y ℝ) (hS : S.PosDef)
    (hlower : ∀ w, (1 / 128 : ℝ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w))
    (Θ : (Y → ℝ) → ℂ) (hΘ : Measurable Θ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖Θ x‖ ≤ B) (A : (X → ℝ) →L[ℝ] (Y → ℝ))
    {a : ℝ} (ha : 0 ≤ a) (hA : ∀ v, ∑ y, (A v y) ^ 2 ≤ a * ∑ x, v x ^ 2)
    (φ : X → ℝ) :
    let ν := multivariateGaussian 0 S
    let F (ψ : X → ℝ) := ∫ z, Θ (A ψ + WithLp.ofLp z) ∂ν
    DifferentiableAt ℝ F φ ∧
      ∑ x, ‖fderiv ℝ F φ (Pi.single x 1)‖ ^ 2 ≤
        (128 * a) * ∫ z, ‖Θ (A φ + WithLp.ofLp z)‖ ^ 2 ∂ν := by
  intro ν F
  have hint (ψ : X → ℝ) :
      Integrable (fun z => Θ (A ψ + WithLp.ofLp z)) ν :=
    Integrable.of_bound (hΘ.comp (measurable_const.add (WithLp.measurable_ofLp _ _))).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun z => hB (A ψ + WithLp.ofLp z))
  obtain ⟨Dr, hDr, hr⟩ := NoiseScore.gaussian_shift_bound S hS hlower
    (fun x => (Θ x).re) (Complex.continuous_re.measurable.comp hΘ) hB0
    (fun x => (Complex.abs_re_le_norm (Θ x)).trans (hB x)) (A φ)
  obtain ⟨Di, hDi, hi⟩ := NoiseScore.gaussian_shift_bound S hS hlower
    (fun x => (Θ x).im) (Complex.continuous_im.measurable.comp hΘ) hB0
    (fun x => (Complex.abs_im_le_norm (Θ x)).trans (hB x)) (A φ)
  let R := Dr.comp A
  let I := Di.comp A
  let J := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  let D := Complex.ofRealCLM.comp R + J.comp I
  have hD : HasFDerivAt F D φ := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp φ (hDr.comp φ A.hasFDerivAt)).add
      (J.hasFDerivAt.comp φ (hDi.comp φ A.hasFDerivAt))
    convert h using 1
    funext ψ
    change (∫ z, Θ (A ψ + WithLp.ofLp z) ∂ν) =
      (↑(∫ z, (Θ (A ψ + WithLp.ofLp z)).re ∂ν) : ℂ) +
        (∫ z, (Θ (A ψ + WithLp.ofLp z)).im ∂ν) • Complex.I
    rw [Algebra.smul_def]
    exact (integral_re_add_im (hint ψ)).symm
  refine ⟨hD.differentiableAt, ?_⟩
  let k := 128 * a
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hscale (v : X → ℝ) : 128 * (A v ⬝ᵥ A v) ≤ k * ∑ x, v x ^ 2 := by
    simpa only [k, mul_assoc, dotProduct, pow_two] using
      mul_le_mul_of_nonneg_left (hA v) (show (0 : ℝ) ≤ 128 by norm_num)
  let fr (z : EuclideanSpace ℝ _) := (Θ (A φ + WithLp.ofLp z)).re ^ 2
  let fi (z : EuclideanSpace ℝ _) := (Θ (A φ + WithLp.ofLp z)).im ^ 2
  have hfr0 : 0 ≤ ∫ z, fr z ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hfi0 : 0 ≤ ∫ z, fi z ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hr' : ∑ x, R (Pi.single x 1) ^ 2 ≤ k * ∫ z, fr z ∂ν :=
    noiseScore_sum_sq R _ (fun v => (hr (A v)).trans
      (by
        rw [mul_right_comm k]
        exact mul_le_mul_of_nonneg_right (hscale v) hfr0)) (mul_nonneg hk hfr0)
  have hi' : ∑ x, I (Pi.single x 1) ^ 2 ≤ k * ∫ z, fi z ∂ν :=
    noiseScore_sum_sq I _ (fun v => (hi (A v)).trans
      (by
        rw [mul_right_comm k]
        exact mul_le_mul_of_nonneg_right (hscale v) hfi0)) (mul_nonneg hk hfi0)
  have hfr : Integrable fr ν :=
    Integrable.of_bound (((Complex.continuous_re.measurable.comp
      (hΘ.comp (measurable_const.add (WithLp.measurable_ofLp _ _)))).pow_const 2).aestronglyMeasurable)
      (B ^ 2) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (hB _)) _)
  have hfi : Integrable fi ν :=
    Integrable.of_bound (((Complex.continuous_im.measurable.comp
      (hΘ.comp (measurable_const.add (WithLp.measurable_ofLp _ _)))).pow_const 2).aestronglyMeasurable)
      (B ^ 2) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (hB _)) _)
  have hsum (x : X) :
      ‖fderiv ℝ F φ (Pi.single x 1)‖ ^ 2 = R (Pi.single x 1) ^ 2 + I (Pi.single x 1) ^ 2 := by
    rw [hD.fderiv, Complex.sq_norm, Complex.normSq_apply]
    simp [D, J, pow_two, Complex.mul_re, Complex.mul_im]
  simp_rw [hsum, Finset.sum_add_distrib]
  refine (add_le_add hr' hi').trans_eq ?_
  rw [← mul_add, ← integral_add hfr hfi]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [fr, fi, pow_two]

end Phi44.Proofs.NoiseScore
