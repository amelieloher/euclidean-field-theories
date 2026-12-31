module

public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stiffness variation of the conditional covariance

The resolvent identity gives the stiffness bound for the short line in
Proposition 8.12, paper line 2138. The two outer kernels retain enough decay
to sum the intermediate sites uniformly in the torus size.
-/

open Matrix Finset Real

namespace Phi44.Proofs

private theorem coef_inverse_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ B,
    Matrix.mul_nonsing_inv B hB, Matrix.mul_one, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

private theorem coef_row_bound {N : ℕ} [NeZero N] {a : ℝ} (ha : 0 < a) (x : TorusSite N) :
    ∑ y, exp (-a * torusDist x y) ≤ (2 * (1 - exp (-(a / 2)))⁻¹) ^ 4 := by
  refine (sum_le_sum fun y _ => exp_le_exp.mpr ?_).trans (levels_sum_exp_dist1 (a / 2) (half_pos ha) x)
  have h := levels_dist1_le_two_dist x y
  nlinarith only [mul_le_mul_of_nonneg_left h ha.le]

private theorem coef_sandwich_bound {N : ℕ} [NeZero N]
    (A B D : Matrix (TorusSite N) (TorusSite N) ℝ) {a P R Q : ℝ}
    (ha : 0 < a) (hP : 0 ≤ P) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hA : ∀ x y, |A x y| ≤ P * exp (-a * torusDist x y))
    (hB : ∀ x y, |B x y| ≤ R * exp (-a * torusDist x y))
    (hD : ∀ x y, |D x y| ≤ Q * exp (-a * torusDist x y))
    (x y : TorusSite N) :
    |(A * B * D) x y| ≤ P * R * Q * ((2 * (1 - exp (-(a / 4)))⁻¹) ^ 4) ^ 2 *
      exp (-(a / 4) * torusDist x y) := by
  let W := (2 * (1 - exp (-(a / 4)))⁻¹) ^ 4
  let L := P * R * Q * exp (-(a / 4) * torusDist x y)
  let f (u : TorusSite N) := exp (-(a / 2) * torusDist x u)
  let g (v : TorusSite N) := exp (-(a / 2) * torusDist v y)
  have hsym (v : TorusSite N) : torusDist v y = torusDist y v := by
    simp only [torusDist, cdist, min_comm]
  have hterm (u v : TorusSite N) : |A x u * B u v * D v y| ≤ L * (f u * g v) := by
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul (hA x u) (hB u v) (abs_nonneg _) (by positivity))
      (hD v y) (abs_nonneg _) (by positivity)).trans ?_
    have ht : torusDist x y ≤ 2 * (torusDist x u + torusDist u v + torusDist v y) := by
      have hh := levels_dist_le_dist1 x y
      have h₁ := levels_dist1_triangle x u y
      have h₂ := levels_dist1_triangle u v y
      have h₁' : (torusDist1 x y : ℝ) ≤ torusDist1 x u + torusDist1 u y := by exact_mod_cast h₁
      have h₂' : (torusDist1 u y : ℝ) ≤ torusDist1 u v + torusDist1 v y := by exact_mod_cast h₂
      linarith only [hh, h₁', h₂', levels_dist1_le_two_dist x u,
        levels_dist1_le_two_dist u v, levels_dist1_le_two_dist v y]
    have he : exp (-a * torusDist x u) * exp (-a * torusDist u v) * exp (-a * torusDist v y) ≤
        exp (-(a / 4) * torusDist x y) * (f u * g v) := by
      dsimp [f, g]
      simp only [← exp_add]
      apply exp_le_exp.mpr
      have hn : 0 ≤ torusDist u v := sqrt_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left ht ha.le, mul_nonneg ha.le hn]
    dsimp [L]
    calc
      _ = P * R * Q *
          (exp (-a * torusDist x u) * exp (-a * torusDist u v) * exp (-a * torusDist v y)) := by ring
      _ ≤ P * R * Q * (exp (-(a / 4) * torusDist x y) * (f u * g v)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hf : ∑ u, f u ≤ W := by
    simpa only [f, W, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using coef_row_bound (half_pos ha) x
  have hg : ∑ v, g v ≤ W := by
    simp only [g, hsym, W]
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using coef_row_bound (half_pos ha) y
  have hsum : (A * B * D) x y = ∑ v, ∑ u, A x u * B u v * D v y := by
    simp only [Matrix.mul_apply, sum_mul]
  rw [hsum]
  calc
    _ ≤ ∑ v, |∑ u, A x u * B u v * D v y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, ∑ u, |A x u * B u v * D v y| := sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, ∑ u, L * (f u * g v) := sum_le_sum fun v _ => sum_le_sum fun u _ => hterm u v
    _ = L * ((∑ u, f u) * ∑ v, g v) := by
      simp only [← mul_sum, ← sum_mul]
    _ ≤ L * (W * W) := mul_le_mul_of_nonneg_left
      (mul_le_mul hf hg (sum_nonneg fun _ _ => exp_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [pow_two]; dsimp [L, W]; ring

/-- Uniform in the torus size and the level, the conditional covariance is
Lipschitz in stiffness with exponential decay in the separation of its sites. -/
public theorem coef_gamma_stiffness (href : GaussianReference.Stmt) :
    ∃ a > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ K > (0 : ℝ),
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ x y, |refGamma b m N ν t x y - refGamma b m N ν' t x y| ≤
        K * |ν - ν'| * exp (-a * torusDist x y / b) := by
  obtain ⟨c, hc, C, hC, href⟩ := href
  refine ⟨c / 4, by positivity, ?_⟩
  intro b _ hb ho
  have hb₀ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  let a := c / (b : ℝ)
  let W := (2 * (1 - exp (-(a / 4)))⁻¹) ^ 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hW : 0 < W := by
    have hh : exp (-(a / 4)) < 1 := exp_lt_one_iff.mpr (by linarith)
    exact pow_pos (mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr hh))) _
  refine ⟨C ^ 3 * W ^ 2, by positivity, ?_⟩
  intro N _ hN m t ht ν hν ν' hν' x y
  let V (p : ℝ) := (refCov b m (b * N) p t)⁻¹
  let H (p : ℝ) := V p + (blockAvg b N)ᵀ * blockAvg b N
  have hN' : Even (b * N) := hN.mul_left _
  have href' p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) := (href b hb ho).1 (b * N) hN' m p hp t ht
  have hunit p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) : IsUnit (H p).det := by
    have hV : (V p).PosDef := (href' p hp).1.inv
    have hgram := posSemidef_conjTranspose_mul_self (blockAvg b N)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hgram
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hV.add_posSemidef hgram).isUnit
  have hres : refGamma b m N ν t - refGamma b m N ν' t =
      refGamma b m N ν t * (V ν' - V ν) * refGamma b m N ν' t := by
    have hh : H ν' - H ν = V ν' - V ν := by dsimp only [H]; abel
    simpa only [refGamma, ← hh] using coef_inverse_difference (H ν) (H ν') (hunit ν hν) (hunit ν' hν')
  have hV (u v : TorusSite (b * N)) : |(V ν' - V ν) u v| ≤ C * |ν - ν'| * exp (-a * torusDist u v) := by
    have hD p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) : |deriv (fun p' => V p' u v) p| ≤
        C * exp (-a * torusDist u v) := by
      have hd := (href' p hp).2.2.2.2.2.1 u v
      have h := (le_add_of_nonneg_left (abs_nonneg (V p u v))).trans
        ((le_add_of_nonneg_right (abs_nonneg (deriv (fun r => (refCov b m (b * N) p r)⁻¹ u v) t))).trans hd)
      refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
      have hca : a ≤ c := div_le_self hc.le hb₀
      have hnn : 0 ≤ torusDist u v := sqrt_nonneg _
      nlinarith only [mul_nonneg (sub_nonneg.mpr hca) hnn]
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun p hp => ((href' p hp).2.1 u v).hasDerivAt.hasDerivWithinAt)
      (fun p hp => (Real.norm_eq_abs _).trans_le (hD p hp))
      (convex_Icc (1 / 2 : ℝ) 2) hν hν'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm ν' ν, mul_right_comm] at h
    exact h
  have hΓ p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) u v :
      |refGamma b m N p t u v| ≤ C * exp (-a * torusDist u v) := by
    rw [show -a * torusDist u v = -c * torusDist u v / b by dsimp [a]; ring]
    exact (href b hb ho).2 N hN m p hp t ht u v
  have hh := coef_sandwich_bound _ _ _ ha hC.le (show 0 ≤ C * |ν - ν'| by positivity) hC.le
    (hΓ ν hν) hV (hΓ ν' hν') x y
  rw [← hres] at hh
  refine hh.trans_eq ?_
  rw [show -(a / 4) * torusDist x y = -(c / 4) * torusDist x y / b by dsimp [a]; ring]
  dsimp only [W]
  ring

end Phi44.Proofs
