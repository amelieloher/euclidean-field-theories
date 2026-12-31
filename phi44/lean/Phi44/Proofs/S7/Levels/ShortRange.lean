module

public import Phi44.Defs.S7.Reference
import Phi44.Proofs.S7.Levels.Geometry
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Resolvent estimate for consecutive levels

The resolvent identity and the final multiplication by the adjoint block average are the
two steps at paper line 763 after the estimate on the inverse covariance.
-/

public section

open scoped Matrix

namespace Phi44.Proofs

private noncomputable def decayPool (a : ℝ) : ℝ := (2 * (1 - Real.exp (-a))⁻¹) ^ 4

private theorem decayPool_nonneg (a : ℝ) : 0 ≤ decayPool a := by
  unfold decayPool
  positivity

private theorem decay_product_sum {N : ℕ} [NeZero N] (a : ℝ) (ha : 0 < a)
    (F G : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G) (x y : TorusSite N)
    (f g : TorusSite N → ℝ)
    (hf : ∀ z, |f z| ≤ F * Real.exp (-(2 * a) * torusDist1 x z))
    (hg : ∀ z, |g z| ≤ G * Real.exp (-a * torusDist1 z y)) :
    |∑ z, f z * g z| ≤ F * G * decayPool a * Real.exp (-a * torusDist1 x y) := by
  have hterm (z : TorusSite N) :
      |f z * g z| ≤ (F * G * Real.exp (-a * torusDist1 x y)) *
        Real.exp (-a * torusDist1 x z) := by
    rw [abs_mul]
    refine (mul_le_mul (hf z) (hg z) (abs_nonneg _) (by positivity)).trans ?_
    have htriangle : (torusDist1 x y : ℝ) ≤ torusDist1 x z + torusDist1 z y := by
      exact_mod_cast levels_dist1_triangle x z y
    have hexp : -(2 * a) * torusDist1 x z + -a * torusDist1 z y ≤
        -a * torusDist1 x y + -a * torusDist1 x z := by
      linarith only [mul_le_mul_of_nonneg_left htriangle ha.le]
    calc
      _ = (F * G) * Real.exp (-(2 * a) * torusDist1 x z + -a * torusDist1 z y) := by
        rw [Real.exp_add]
        ring
      _ ≤ (F * G) * Real.exp (-a * torusDist1 x y + -a * torusDist1 x z) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = _ := by rw [Real.exp_add, mul_assoc (F * G)]
  calc
    _ ≤ ∑ z, |f z * g z| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ z, (F * G * Real.exp (-a * torusDist1 x y)) * Real.exp (-a * torusDist1 x z) :=
      Finset.sum_le_sum (fun z _ => hterm z)
    _ = (F * G * Real.exp (-a * torusDist1 x y)) * ∑ z, Real.exp (-a * torusDist1 x z) :=
      Finset.mul_sum .. |>.symm
    _ ≤ (F * G * Real.exp (-a * torusDist1 x y)) * decayPool a :=
      mul_le_mul_of_nonneg_left (levels_sum_exp_dist1 a ha x) (by positivity)
    _ = _ := by ring

private theorem decay_product_sum_right {N : ℕ} [NeZero N] (a : ℝ) (ha : 0 < a)
    (F G : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G) (x y : TorusSite N)
    (f g : TorusSite N → ℝ)
    (hf : ∀ z, |f z| ≤ F * Real.exp (-a * torusDist1 x z))
    (hg : ∀ z, |g z| ≤ G * Real.exp (-(2 * a) * torusDist1 z y)) :
    |∑ z, f z * g z| ≤ G * F * decayPool a * Real.exp (-a * torusDist1 x y) := by
  simp_rw [mul_comm (f _)]
  rw [levels_dist1_symm x y]
  exact decay_product_sum a ha G F hG hF y x g f
    (fun z => levels_dist1_symm y z ▸ hg z) (fun z => levels_dist1_symm z x ▸ hf z)

private theorem levels_resolvent_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ B, Matrix.mul_nonsing_inv B
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hB.isUnit), Matrix.mul_one,
    Matrix.nonsing_inv_mul A (Matrix.isUnit_iff_isUnit_det _ |>.mp hA.isUnit), Matrix.one_mul]

private theorem levels_precision_add_block_posDef {N' b : ℕ} [NeZero N'] [NeZero b]
    (C : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ) (hC : C.PosDef) :
    (C⁻¹ + (blockAvg b N')ᵀ * blockAvg b N').PosDef := by
  apply hC.inv.add_posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (blockAvg b N')

private theorem levels_block_decay {b N' : ℕ} [NeZero b] [NeZero N'] (a : ℝ) (ha : 0 ≤ a)
    (z : TorusSite (b * N')) (y' : TorusSite N') :
    |blockAvg b N' y' z| ≤ ((b : ℝ) ^ 3)⁻¹ * Real.exp (4 * a * b) *
      Real.exp (-(2 * a) * torusDist1 z (scaleSite b y')) := by
  unfold blockAvg
  rw [Matrix.of_apply]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [Real.one_le_exp_iff]
    have hdist := levels_block_dist1 h
    linarith only [mul_le_mul_of_nonneg_left hdist ha]
  · rw [abs_zero]
    positivity

/-- At fixed block size, exponential control of the inverse covariance difference passes to
the conditional covariance and then to the conditional mean. -/
theorem levels_resolvent_and_mean {b : ℕ} [NeZero b] (a G : ℝ)
    (ha : 0 < a) (hG : 0 ≤ G) :
    ∃ CΓ ≥ 0, ∃ CJ ≥ 0, ∀ D : ℝ, 0 ≤ D → ∀ (N' : ℕ) [NeZero N'] (m : ℕ) (ν t : ℝ),
      Matrix.PosDef (refCov b m (b * N') ν t) →
      Matrix.PosDef (refCov b (m - 1) (b * N') ν t) →
      (∀ x y, |(refCov b m (b * N') ν t)⁻¹ x y - (refCov b (m - 1) (b * N') ν t)⁻¹ x y| ≤
        D * Real.exp (-a * torusDist1 x y)) →
      (∀ x y, |refGamma b m N' ν t x y| ≤ G * Real.exp (-(2 * a) * torusDist1 x y)) →
      (∀ x y, |refGamma b (m - 1) N' ν t x y| ≤ G * Real.exp (-(2 * a) * torusDist1 x y)) →
      (∀ x y, |refGamma b m N' ν t x y - refGamma b (m - 1) N' ν t x y| ≤
        CΓ * D * Real.exp (-a * torusDist1 x y)) ∧
      (∀ x y', |refJ b m N' ν t x y' - refJ b (m - 1) N' ν t x y'| ≤
        CJ * D * Real.exp (-a * torusDist1 x (scaleSite b y'))) := by
  let C₁ := G * decayPool a
  let CΓ := G * C₁ * decayPool a
  let B := ((b : ℝ) ^ 3)⁻¹ * Real.exp (4 * a * b)
  have hpool := decayPool_nonneg a
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hCΓ : 0 ≤ CΓ := by dsimp [CΓ]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨CΓ, hCΓ, B * CΓ * decayPool a, by positivity, ?_⟩
  intro D hD N' _ m ν t hCm hCp hdiff hΓm hΓp
  let Q := (refCov b (m - 1) (b * N') ν t)⁻¹ - (refCov b m (b * N') ν t)⁻¹
  have hQ (x y : TorusSite (b * N')) : |Q x y| ≤ D * Real.exp (-a * torusDist1 x y) := by
    simpa only [Q, Matrix.sub_apply, abs_sub_comm] using hdiff x y
  have hres : refGamma b m N' ν t - refGamma b (m - 1) N' ν t =
      refGamma b m N' ν t * Q * refGamma b (m - 1) N' ν t := by
    unfold refGamma
    rw [levels_resolvent_sub _ _ (levels_precision_add_block_posDef _ hCm)
      (levels_precision_add_block_posDef _ hCp)]
    simp only [add_sub_add_right_eq_sub, Q]
  have hmid (x y : TorusSite (b * N')) :
      |(refGamma b m N' ν t * Q) x y| ≤ C₁ * D * Real.exp (-a * torusDist1 x y) := by
    rw [Matrix.mul_apply]
    convert decay_product_sum a ha G D hG hD x y _ _ (hΓm x) (hQ · y) using 1
    dsimp [C₁]
    ring
  have hΓ (x y : TorusSite (b * N')) :
      |refGamma b m N' ν t x y - refGamma b (m - 1) N' ν t x y| ≤
        CΓ * D * Real.exp (-a * torusDist1 x y) := by
    rw [← Matrix.sub_apply, hres, Matrix.mul_apply]
    convert decay_product_sum_right a ha (C₁ * D) G (by positivity) hG x y _ _
      (hmid x) (hΓp · y) using 1
    dsimp [CΓ]
    ring
  refine ⟨hΓ, fun x y' => ?_⟩
  rw [← Matrix.sub_apply, refJ, refJ, ← Matrix.sub_mul, Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.transpose_apply]
  convert decay_product_sum_right a ha (CΓ * D) B (by positivity) hB x (scaleSite b y') _ _
    (hΓ x) (fun z => levels_block_decay a ha.le z y') using 1
  ring

end Phi44.Proofs
