module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.Foundations.GaussianParts.Shift
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# A Gaussian mean of a function that is only measurable

Paper `paper/phi44eps.tex`, Lemma 20.2(ii) and line 8722: "The step from `h_{-1}` to `h_0` serves to make `w̄` differentiable". Let `f` be measurable and of polynomial growth, and let `S` be positive definite. Then `u(k) = 𝔼[f(k + ζ)]`,
with a Gaussian vector `ζ` with the covariance `S`, is in the class of functions that are differentiated twice (`isTame_shift`). The first derivative is bounded by `gaussianShift`, and `∂_y u = 𝔼[(S⁻¹ζ)_y f(k + ζ)]` is again a combination
of means of this form.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44Eps.Proofs.LowerIdentity

variable {X : Type} [Fintype X]

theorem polyLipschitz_mul {u v : (X → ℝ) → ℝ} (hu : PolyLipschitz u) (hv : PolyLipschitz v) : PolyLipschitz fun k => u k * v k := by
  obtain ⟨C, m, hC, hug, hul⟩ := growth_of_polyLipschitz hu
  obtain ⟨D, n, hD, hvg, hvl⟩ := growth_of_polyLipschitz hv
  refine ⟨2 * (C * D), m + n, fun x y => ?_⟩
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 : 0 ≤ ‖y‖ := norm_nonneg y
  have hx : |v x| ≤ D * (1 + ‖x‖ + ‖y‖) ^ n := (hvg x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) hD)
  have hy : |u y| ≤ C * (1 + ‖x‖ + ‖y‖) ^ m := (hug y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) hC)
  have e : u x * v x - u y * v y = (u x - u y) * v x + u y * (v x - v y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖ * (D * (1 + ‖x‖ + ‖y‖) ^ n) + C * (1 + ‖x‖ + ‖y‖) ^ m * (D * (1 + ‖x‖ + ‖y‖) ^ n * ‖x - y‖) :=
        add_le_add (mul_le_mul (hul x y) hx (abs_nonneg _) (by positivity)) (mul_le_mul hy (hvl x y) (abs_nonneg _) (by positivity))
    _ = _ := by rw [pow_add]; ring

theorem polyLipschitz_sub {u v : (X → ℝ) → ℝ} (hu : PolyLipschitz u) (hv : PolyLipschitz v) : PolyLipschitz fun k => u k - v k := by
  obtain ⟨C, m, hC, -, hul⟩ := growth_of_polyLipschitz hu
  obtain ⟨D, n, hD, -, hvl⟩ := growth_of_polyLipschitz hv
  refine ⟨C + D, m + n, fun x y => ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ + ‖y‖ := by linarith [norm_nonneg x, norm_nonneg y]
  have e : u x - v x - (u y - v y) = (u x - u y) - (v x - v y) := by ring
  rw [e, add_mul, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((hul x y).trans ?_) ((hvl x y).trans ?_)) <;>
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 ?_) (by assumption)) (norm_nonneg _)
  · exact Nat.le_add_right m n
  · exact Nat.le_add_left n m

/-- All moments of a Gaussian vector. -/
theorem integrable_norm_pow_gaussian [DecidableEq X] (S : Matrix X X ℝ) (n : ℕ) : Integrable (fun z : X → ℝ => ‖z‖ ^ n) (centredGaussian S) :=
  have _hG := ObsEnergy.isGaussian_centredGaussian S
  (IsGaussian.memLp_id (centredGaussian S) n (ENNReal.natCast_ne_top n)).integrable_norm_pow'

theorem isProbabilityMeasure_gaussian [DecidableEq X] (S : Matrix X X ℝ) : IsProbabilityMeasure (centredGaussian S) :=
  have hG := ObsEnergy.isGaussian_centredGaussian S
  hG.toIsProbabilityMeasure

section Shift

variable [DecidableEq X] {S : Matrix X X ℝ} {f : (X → ℝ) → ℝ} {C : ℝ} {m : ℕ}

omit [DecidableEq X] in
private theorem shift_le (k z : X → ℝ) : 1 + ‖k + z‖ ≤ (1 + ‖k‖) * (1 + ‖z‖) := by
  nlinarith [norm_add_le k z, norm_nonneg k, norm_nonneg z, mul_nonneg (norm_nonneg k) (norm_nonneg z)]

omit [DecidableEq X] in
private theorem sq_bound (hC : 0 ≤ C) (hb : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) (k z : X → ℝ) : f (k + z) ^ 2 ≤ (C * (1 + ‖k‖) ^ m) ^ 2 * (1 + ‖z‖) ^ (m * 2) := by
  rw [← sq_abs, pow_mul, ← mul_pow, mul_assoc, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (shift_le k z) m) hC)) 2

private theorem integrable_weight (S : Matrix X X ℝ) (n : ℕ) : Integrable (fun z : X → ℝ => (1 + ‖z‖) ^ n) (centredGaussian S) :=
  have _hP := isProbabilityMeasure_gaussian S
  LowerChainPath.integrable_add_pow (fun z => norm_nonneg z) continuous_norm.aestronglyMeasurable (integrable_norm_pow_gaussian S) zero_le_one n

private theorem memLp_shift (hf : Measurable f) (hC : 0 ≤ C) (hb : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) (k : X → ℝ) : MemLp (fun z => f (k + z)) 2 (centredGaussian S) := by
  have hfm : Measurable fun z => f (k + z) := hf.comp (measurable_const_add k)
  rw [memLp_two_iff_integrable_sq hfm.aestronglyMeasurable]
  refine ((integrable_weight S (m * 2)).const_mul ((C * (1 + ‖k‖) ^ m) ^ 2)).mono' (hfm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_bound hC hb k z

private theorem single_dot (y : X) (w : X → ℝ) : (Pi.single y 1 : X → ℝ) ⬝ᵥ w = w y := by rw [single_one_dotProduct]

/-- The mean is differentiable and in the class `PolyLipschitz`. -/
private theorem polyLipschitz_shift (hS : S.PosDef) (hf : Measurable f) (hC : 0 ≤ C) (hb : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) :
    Differentiable ℝ (fun k => ∫ z, f (k + z) ∂centredGaussian S) ∧ PolyLipschitz fun k => ∫ z, f (k + z) ∂centredGaussian S := by
  have hu := gaussianShift X S f hS hf (memLp_shift hf hC hb)
  set u : (X → ℝ) → ℝ := fun k => ∫ z, f (k + z) ∂centredGaussian S with hudef
  have hd : Differentiable ℝ u := fun k => (hu k 0).1
  set M := ∫ z : X → ℝ, (1 + ‖z‖) ^ (m * 2) ∂centredGaussian S with hM
  have hM0 : 0 ≤ M := integral_nonneg fun z => by positivity
  have hc (y : X) : 0 ≤ (Pi.single y 1 : X → ℝ) ⬝ᵥ (S⁻¹ *ᵥ Pi.single y 1) := by simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg (Pi.single y 1)
  have hg (k : X → ℝ) (y : X) : |fderiv ℝ u k (Pi.single y 1)| ≤ √(((Pi.single y 1 : X → ℝ) ⬝ᵥ (S⁻¹ *ᵥ Pi.single y 1)) * M) * C * (1 + ‖k‖) ^ m := by
    have h1 := (hu k (Pi.single y 1)).2.2
    rw [single_dot] at h1
    refine abs_le_of_sq_le_sq (h1.trans ?_) (by positivity)
    have h2 : ∫ z, f (k + z) ^ 2 ∂centredGaussian S ≤ (C * (1 + ‖k‖) ^ m) ^ 2 * M := by
      rw [hM, ← integral_const_mul]
      exact integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) ((integrable_weight S (m * 2)).const_mul _) (.of_forall fun z => sq_bound hC hb k z)
    refine (mul_le_mul_of_nonneg_left h2 (hc y)).trans_eq ?_
    rw [mul_assoc, mul_pow (√_), Real.sq_sqrt (mul_nonneg (hc y) hM0)]
    ring
  set D := ∑ y : X, √(((Pi.single y 1 : X → ℝ) ⬝ᵥ (S⁻¹ *ᵥ Pi.single y 1)) * M) * C with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun y _ => by positivity
  refine ⟨hd, D, m, fun x y => ?_⟩
  refine (convex_closedBall (0 : X → ℝ) (‖x‖ + ‖y‖)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hd z) (fun z hz => ?_) ?_ ?_
  · rw [mem_closedBall_zero_iff] at hz
    refine (opNorm_le_sum _).trans ((Finset.sum_le_sum fun y _ => hg z y).trans ?_)
    rw [← Finset.sum_mul, ← hD, add_assoc]
    gcongr
  · rw [mem_closedBall_zero_iff]
    exact le_add_of_nonneg_left (norm_nonneg x)
  · rw [mem_closedBall_zero_iff]
    exact le_add_of_nonneg_right (norm_nonneg y)

/-- **A Gaussian mean of a measurable function of polynomial growth is differentiated twice.** -/
theorem isTame_shift (hS : S.PosDef) (hf : Measurable f) (hb : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) : IsTame fun k => ∫ z, f (k + z) ∂centredGaussian S := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hb 0)
  obtain ⟨hd, hp⟩ := polyLipschitz_shift hS hf hC hb
  refine isTame_of_isTrialFunction ⟨hd, hp, fun y => ?_⟩
  let l : (X → ℝ) → ℝ := fun z => (S⁻¹ *ᵥ z) y
  have hl : Measurable l := (by simp only [l, Matrix.mulVec, dotProduct]; fun_prop : Continuous l).measurable
  set a := ∑ x, |S⁻¹ y x| with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hla (z : X → ℝ) : |l z| ≤ a * ‖z‖ := by
    simp only [l, Matrix.mulVec, dotProduct]
    rw [ha, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z x) (abs_nonneg _)
  have hlp : PolyLipschitz l := ⟨a, 0, fun z z' => by
    have h1 : l z - l z' = l (z - z') := by simp only [l, Matrix.mulVec_sub, Pi.sub_apply]
    rw [h1, pow_zero, mul_one]
    exact hla _⟩
  have hhb (z : X → ℝ) : |l z * f z| ≤ a * C * (1 + ‖z‖) ^ (m + 1) := by
    rw [abs_mul]
    calc |l z| * |f z| ≤ (a * (1 + ‖z‖)) * (C * (1 + ‖z‖) ^ m) := mul_le_mul ((hla z).trans (mul_le_mul_of_nonneg_left (by linarith) ha0)) (hb z) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 := (polyLipschitz_shift hS (hl.mul hf) (by positivity) hhb).2
  have hu := gaussianShift X S f hS hf (memLp_shift hf hC hb)
  have hP := isProbabilityMeasure_gaussian S
  have e : (fun k => spinGradient (fun k => ∫ z, f (k + z) ∂centredGaussian S) k y) =
      fun k => ∫ z, l (k + z) * f (k + z) ∂centredGaussian S - l k * ∫ z, f (k + z) ∂centredGaussian S := by
    funext k
    have h3 := (hu k (Pi.single y 1)).2.1
    rw [single_dot] at h3
    refine h3.trans ?_
    have i1 : Integrable (fun z => l (k + z) * f (k + z)) (centredGaussian S) := (memLp_shift (hl.mul hf) (by positivity) hhb k).integrable one_le_two
    rw [← integral_const_mul, ← integral_sub i1 (((memLp_shift hf hC hb k).integrable one_le_two).const_mul _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [single_dot, l, Matrix.mulVec_add, Pi.add_apply]
    ring
  rw [e]
  exact polyLipschitz_sub h2 (polyLipschitz_mul hlp hp)

end Shift

end Phi44Eps.Proofs.LowerIdentity
