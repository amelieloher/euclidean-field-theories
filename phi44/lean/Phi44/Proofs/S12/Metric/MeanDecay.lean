module

public import Phi44.Defs.S7.Admissible
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7b.Contract.Growth

/-!
# Entry decay of the mean transported form

The kernel estimate in paper lines 4009–4014 uses the pointwise link
bound and the averaged fine form bound. The last line of Step 6 follows
by combining this with the uniform entry bound from the quadratic form.
-/

open Filter MeasureTheory Finset Real
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private noncomputable def decay (r : ℝ) {P : ℕ} (x y : TorusSite P) := exp (-r * torusDist x y)

private theorem metric_mean_kernel {r c : ℝ} (hr : 0 < r) (hc : 2 * r ≤ c) (hb : 8 ≤ (b : ℝ))
    (y z : TorusSite N) :
    (∑ x : TorusSite (b * N), ∑ u : TorusSite (b * N),
      decay (c / b) x (scaleSite b y) * decay (r / 4) x u * decay (c / b) u (scaleSite b z)) ≤
      (coerciveExpMass (c / (2 * b)) * coerciveExpMass (r / 8)) * decay (r / 2) y z := by
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hc₀ : 0 < c := (by positivity : 0 < 2 * r).trans_le hc
  let L := coerciveExpMass (c / (2 * b))
  let M := coerciveExpMass (r / 8)
  let Y := scaleSite b y
  let Z := scaleSite b z
  let D := fun x u : TorusSite (b * N) => torusDist Y x + torusDist x u + torusDist u Z
  have hpt (x u : TorusSite (b * N)) :
      decay (c / b) x Y * decay (r / 4) x u * decay (c / b) u Z ≤
        decay (r / 2) y z * (decay (c / (2 * b)) Y x * decay (r / 8) x u) := by
    have h₁ : (b : ℝ) * torusDist y z ≤ 2 * D x u := by
      exact (contract_scaled_dist_le (b := b) y z).trans (mul_le_mul_of_nonneg_left
        (by linarith only [coercive_dist_triangle Y x u, coercive_dist_triangle Y u Z]) (by norm_num))
    have h₂ : r / b ≤ r / 8 := (div_le_iff₀ hb₀).mpr (by nlinarith only [hb, hr])
    have h₃ : r / b ≤ c / (2 * b) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (show r ≤ c / 2 by linarith only [hc]) hb₀.le
    have h₄ : (r / 2) * torusDist y z ≤ (r / b) * D x u := by
      apply le_of_mul_le_mul_right _ hb₀
      field_simp [hb₀.ne']
      linarith only [h₁]
    have h₅ := mul_le_mul_of_nonneg_right h₂ (coercive_dist_nonneg x u)
    have h₆ := mul_le_mul_of_nonneg_right h₃ (coercive_dist_nonneg Y x)
    have h₇ := mul_le_mul_of_nonneg_right h₃ (coercive_dist_nonneg u Z)
    have h₈ := mul_nonneg (div_nonneg hc₀.le (by positivity : (0 : ℝ) ≤ 2 * b)) (coercive_dist_nonneg u Z)
    simp only [decay, ← exp_add, coercive_dist_comm x Y]
    apply exp_le_exp.mpr
    simp only [D, mul_add] at h₄
    linarith only [h₄, h₅, h₆, h₇, h₈,
      show (c / (2 * (b : ℝ))) * torusDist Y x * 2 = c / b * torusDist Y x by ring,
      show (c / (2 * (b : ℝ))) * torusDist u Z * 2 = c / b * torusDist u Z by ring]
  calc
    _ ≤ ∑ x, ∑ u, decay (r / 2) y z * (decay (c / (2 * b)) Y x * decay (r / 8) x u) :=
      sum_le_sum fun x _ => sum_le_sum fun u _ => hpt x u
    _ = decay (r / 2) y z * ∑ x, decay (c / (2 * b)) Y x * ∑ u, decay (r / 8) x u := by
      simp only [mul_sum]
    _ ≤ decay (r / 2) y z * ((∑ x, decay (c / (2 * b)) Y x) * M) := by
      rw [sum_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (coercive_sum_exp _ (by positivity) x) (exp_nonneg _)) (exp_nonneg _)
    _ ≤ decay (r / 2) y z * (L * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (coercive_sum_exp _ (by positivity) Y) (coerciveExpMass_pos (by positivity : 0 < r / 8)).le)
        (exp_nonneg _)
    _ = _ := by rw [mul_comm]

/-- Step 6 entry decay on a joint probability space carrying the fine form
and the transfer link. The mean bound uses only the first absolute moments
of the fine form. -/
public theorem metric_mean_entry_decay {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r c A B : ℝ} (hr : 0 < r) (hc : 2 * r ≤ c) (hb : 8 ≤ (b : ℝ)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Q : Ω → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (J : Ω → Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hQ : ∀ x u, Integrable (fun ω => Q ω x u) μ ∧ ∫ ω, |Q ω x u| ∂μ ≤ B * exp (-(r / 4) * torusDist x u))
    (hJm : ∀ x y, AEStronglyMeasurable (fun ω => J ω x y) μ)
    (hJ : ∀ ω x y, |J ω x y| ≤ A * exp (-c * torusDist x (scaleSite b y) / b))
    (y z : TorusSite N) :
    let F := fun ω => ((J ω)ᵀ * Q ω * J ω) y z
    Integrable F μ ∧
      |((b : ℝ) ^ 2)⁻¹ * ∫ ω, F ω ∂μ| ≤
        (((b : ℝ) ^ 2)⁻¹ * A ^ 2 * (coerciveExpMass (c / (2 * b)) * coerciveExpMass (r / 8))) *
          B * exp (-(r / 2) * torusDist y z) := by
  let K := fun (x : TorusSite (b * N)) (w : TorusSite N) => decay (c / b) x (scaleSite b w)
  have hJ' (ω x w) : |J ω x w| ≤ A * K x w := by
    simpa only [K, decay, mul_div_right_comm, neg_div] using hJ ω x w
  let F := fun x u ω => J ω x y * Q ω x u * J ω u z
  let C := fun x u => (A * K x y) * (A * K u z)
  have hp (x u ω) : |F x u ω| ≤ C x u * |Q ω x u| := by
    simp only [F, abs_mul]
    rw [mul_assoc, mul_comm |Q ω x u|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hJ' ω x y) (hJ' ω u z) (abs_nonneg _) (mul_nonneg hA (exp_nonneg _))) (abs_nonneg _)
  have hi (x u) : Integrable (F x u) μ := by
    refine (((hQ x u).1.abs).const_mul (C x u)).mono'
      (((hJm x y).mul (hQ x u).1.aestronglyMeasurable).mul (hJm u z)) ?_
    exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hp x u ω
  have he (ω) : ((J ω)ᵀ * Q ω * J ω) y z = ∑ u, ∑ x, F x u ω := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul, F]
  simp only [he]
  refine ⟨integrable_finsetSum _ (fun u _ => integrable_finsetSum _ fun x _ => hi x u), ?_⟩
  have hInt (x u) : |∫ ω, F x u ω ∂μ| ≤ C x u * (B * decay (r / 4) x u) := by
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ ω, C x u * |Q ω x u| ∂μ := integral_mono (hi x u).abs ((hQ x u).1.abs.const_mul _) (hp x u)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hQ x u).2 (by dsimp [C, K, decay]; positivity)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun x _ => hi x u)]
  simp_rw [integral_finsetSum _ (fun x _ => hi x _)]
  have he' : (∑ u, ∑ x, C x u * (B * decay (r / 4) x u)) =
      (A ^ 2 * B) * ∑ x, ∑ u, K x y * decay (r / 4) x u * K u z := by
    rw [sum_comm]
    simp only [mul_sum, C]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by ring
  calc
    _ ≤ ((b : ℝ) ^ 2)⁻¹ * ∑ u, ∑ x, |∫ ω, F x u ω ∂μ| := by
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      exact sum_le_sum fun u _ => abs_sum_le_sum_abs _ _
    _ ≤ ((b : ℝ) ^ 2)⁻¹ * ((A ^ 2 * B) * ∑ x, ∑ u, K x y * decay (r / 4) x u * K u z) := by
      rw [← he']
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun x _ => hInt x u) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (metric_mean_kernel hr hc hb y z) (by positivity : 0 ≤ A ^ 2 * B)
      refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg (b : ℝ)))).trans_eq ?_
      unfold decay
      ring

/-- The geometric-mean argument of paper line 4015. The initial geometric
decay can have a larger prefactor, because the uniform estimate has a
prefactor independent of the induction constant. -/
public theorem metric_mean_decay_interpolate {A B C r d x : ℝ} (hC : 0 ≤ C)
    (hBC : A * B ≤ C)
    (hdecay : |x| ≤ A * C * Real.exp (-(r / 2) * d)) (hbound : |x| ≤ B) :
    |x| ≤ C * Real.exp (-(r / 4) * d) := by
  have h := mul_le_mul hdecay hbound (abs_nonneg x) ((abs_nonneg x).trans hdecay)
  have hc := mul_le_mul_of_nonneg_right hBC (mul_nonneg hC (Real.exp_pos (-(r / 2) * d)).le)
  have he : (Real.exp (-(r / 4) * d)) ^ 2 = Real.exp (-(r / 2) * d) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hsq : |x| ^ 2 ≤ (C * Real.exp (-(r / 4) * d)) ^ 2 := by
    rw [mul_pow, he]
    nlinarith only [h, hc]
  exact le_of_sq_le_sq hsq (mul_nonneg hC (Real.exp_pos _).le)

end Phi44.Proofs
