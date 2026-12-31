module

public import Phi44.Defs.S8b.BareDerivative
import Phi44.Proofs.S7.Levels.Geometry
import Phi44.Proofs.S7.Capacity.Weighted
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S8b.Zstep.FitDerivative

/-! # Weighted row bounds for the differentiated fit (paper lines 2215 and 2245) -/

open Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem zstep_firstCoordSq_le_dist_sq (y : TorusSite N) :
    firstCoordSq y ≤ torusDist 0 y ^ 2 := by
  have he : |((y 0).valMinAbs : ℝ)| = (cdist ((0 : TorusSite N) 0) (y 0) : ℝ) := by
    rw [cdist_eq_valMinAbs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    change _ = (((0 - y 0).valMinAbs.natAbs : ℕ) : ℝ)
    rw [zero_sub, ZMod.natAbs_valMinAbs_neg]
  rw [torusDist, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), firstCoordSq,
    ← sq_abs, he]
  exact Finset.single_le_sum (f := fun k => (cdist ((0 : TorusSite N) k) (y k) : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4))

private theorem zstep_sq_le_exp (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 ≤ s) :
    s ^ 2 ≤ (2 / r) ^ 2 * Real.exp (r * s) := by
  have h := Real.add_one_le_exp (r * s / 2)
  have he : s ≤ 2 / r * Real.exp (r * s / 2) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).2
    linarith
  calc
    s ^ 2 ≤ (2 / r * Real.exp (r * s / 2)) ^ 2 := pow_le_pow_left₀ hs he 2
    _ = _ := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, add_halves]

/-- At positive rate the weighted row bound controls the second moment. -/
public theorem zstep_secondMoment_le {r ε : ℝ} (hr : 0 < r)
    {F : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hF : ∑ y, Real.exp (r * torusDist 0 y) * |F 0 y| ≤ ε) :
    |secondMoment F| ≤ (2 / r) ^ 2 * ε := by
  unfold secondMoment
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, (2 / r) ^ 2 * (Real.exp (r * torusDist 0 y) * |F 0 y|) := by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((zstep_firstCoordSq_le_dist_sq y).trans
        (zstep_sq_le_exp r hr _ (Real.sqrt_nonneg _))) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hF (sq_nonneg _)

/-- The weighted Hessian remainder controls the partial bare-mass derivative
of the stiffness equation. -/
public theorem zstep_scaled_stiffness_le {b : ℕ} [NeZero b] {m : ℕ}
    {r ν t ε D d : ℝ} {Hdot : TorusField N → ℝ} (hr : 0 < r) (hd : 1 / 2 ≤ d)
    (hR : DerivRemainderLE b m N r ν t Hdot ε)
    (hfit : shapeDefect b m N ν t (refAvgHessian b m N ν t Hdot) +
      d * (((b : ℝ) ^ m)⁻¹ ^ 2 * D) = 0) :
    ((b : ℝ) ^ m)⁻¹ ^ 2 * |D| ≤ 2 * (2 / r) ^ 2 * ε := by
  have h := zstep_secondMoment_le (F := fun x y => refAvgHessian b m N ν t Hdot x y -
    zCirc b m N ν t Hdot * refInvDerivT b m N ν t x y) hr (hR.2.2.2.2.2.2.1 0)
  rw [← zstep_shapeDefect_eq_remainder] at h
  have hd0 : 0 ≤ d := by linarith
  have he : shapeDefect b m N ν t (refAvgHessian b m N ν t Hdot) =
      -(d * (((b : ℝ) ^ m)⁻¹ ^ 2 * D)) := eq_neg_of_add_eq_zero_left hfit
  rw [he, abs_neg, abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_nonneg (sq_nonneg _)] at h
  have hmul := mul_le_mul_of_nonneg_right hd
    (mul_nonneg (sq_nonneg (((b : ℝ) ^ m)⁻¹)) (abs_nonneg D))
  linarith only [h, hmul]

/-- The exponentially weighted sum from line 1657 is uniform in the torus. -/
public theorem zstep_sum_exp_dist_le {r : ℝ} (hr : 0 < r) (x : TorusSite N) :
    ∑ y, Real.exp (-r * torusDist x y) ≤ (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4 := by
  refine (Finset.sum_le_sum (g := fun y => Real.exp (-(r / 2) * (torusDist1 x y : ℝ)))
    (fun y _ => Real.exp_le_exp.mpr ?_)).trans (levels_sum_exp_dist1 (r / 2) (by positivity) x)
  nlinarith only [mul_nonneg (show 0 ≤ r / 2 by positivity)
    (sub_nonneg.mpr (levels_dist1_le_two_dist x y))]

/-- At double rate a two-index envelope controls the weighted row bound, as
used in lines 2094 and 2245. -/
public theorem zstep_weighted_env_le {r : ℝ} (hr : 0 < r) (x : TorusSite N) :
    ∑ y, Real.exp (r * torusDist x y) * env (2 * r) 1 ![x, y] ≤
      ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 := by
  let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
  have hW : 0 ≤ W := by dsimp [W]; positivity
  calc
    _ ≤ ∑ y, ∑ z : TorusSite N, Real.exp (-r * torusDist z x) * Real.exp (-r * torusDist z y) := by
      apply Finset.sum_le_sum
      intro y _
      rw [env, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      simp only [Pi.one_apply, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := capacity_dist_triangle x z y
      rw [torusDist_comm x z] at hh
      nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hh)]
    _ = ∑ z : TorusSite N, Real.exp (-r * torusDist z x) * ∑ y, Real.exp (-r * torusDist z y) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ z : TorusSite N, Real.exp (-r * torusDist z x) * W := by
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (zstep_sum_exp_dist_le hr z)
        (Real.exp_nonneg _)
    _ ≤ W ^ 2 := by
      rw [← Finset.sum_mul, sq]
      simp_rw [torusDist_comm _ x]
      exact mul_le_mul_of_nonneg_right (zstep_sum_exp_dist_le hr x) hW

/-- Finite certificates can be used at any larger tolerance without choosing
a least remainder. -/
public theorem zstep_remainder_recursion {b : ℕ} [NeZero b] {m : ℕ}
    {r ν t c d z z₀ g ε : ℝ} {Hdot : TorusField N → ℝ}
    (hc : c ≤ 1 / 2) (hd : 0 ≤ d) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (hz₀ : |z₀| ≤ 2 * z) (hR : DerivRemainderLE b m N r ν t Hdot (c * ε + d * g * |z₀|)) :
    DerivRemainderLE b m N r ν t Hdot (ε / 2 + 2 * d * g * z) := by
  apply hR.mono
  have h₁ := mul_le_mul_of_nonneg_right hc hε
  have h₂ := mul_le_mul_of_nonneg_left hz₀ (mul_nonneg hd hg)
  linarith only [h₁, h₂]

/-- The weighted Hessian bound forces every tolerance to be nonnegative. -/
public theorem zstep_remainder_nonneg {b : ℕ} [NeZero b] {m : ℕ}
    {r ν t ε : ℝ} {Hdot : TorusField N → ℝ} (h : DerivRemainderLE b m N r ν t Hdot ε) :
    0 ≤ ε :=
  (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans
    (h.2.2.2.2.2.2.1 0)

/-- If the differentiated mass equation is known and the stiffness derivative
of the Hessian total is at most (Cg), the difference of the two mass
derivatives is controlled by the original remainder tolerance. -/
public theorem zstep_mass_difference_le {D d T C g ε z z₀ : ℝ}
    (hT : 1 / 9 ≤ T) (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hd : |d| ≤ C * g) (hD : |D| ≤ ε) (heq : z - z₀ = D * d / T) :
    |z - z₀| ≤ 9 * C * g * ε := by
  have hT₀ : 0 < T := by linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans hD
  rw [heq, abs_div, abs_mul, abs_of_pos hT₀]
  apply (div_le_iff₀ hT₀).2
  calc
    |D| * |d| ≤ ε * (C * g) := mul_le_mul hD hd (abs_nonneg _) hε
    _ = (9 * C * g * ε) * (1 / 9) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)

/-- Pointwise algebra for the ratio in line 2247, using any error bounds
for the two endpoint masses and the transported Gaussian total. -/
public theorem zstep_ratio_bound {z Z z₀ Z₀ γ g a C₀ C₁ C₂ : ℝ}
    (hz : 0 < z) (ha : 0 ≤ a)
    (h₀ : |z - z₀| ≤ C₀ * g ^ 2 * z) (h₁ : |Z - Z₀| ≤ C₁ * g ^ 2 * z)
    (h₂ : |Z₀ - z₀ * γ| ≤ C₂ * (g ^ 2 + a) * z) :
    |Z / z - γ| ≤ (|C₀| * |γ| + |C₁| + C₂) * (g ^ 2 + a) := by
  have hb₀ : |z₀ - z| ≤ |C₀| * g ^ 2 * z := by
    rw [abs_sub_comm]
    exact h₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hz.le)
  have hb₁ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg _)) hz.le)
  have hediv : Z / z - γ = (Z - z * γ) / z := by field_simp
  rw [hediv, abs_div, abs_of_pos hz]
  apply (div_le_iff₀ hz).2
  have he' : Z - z * γ = (Z - Z₀) + (Z₀ - z₀ * γ) + (z₀ - z) * γ := by ring
  calc
    _ ≤ |Z - Z₀| + |Z₀ - z₀ * γ| + |(z₀ - z) * γ| := by
      rw [he']
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ _ := by
      rw [abs_mul]
      have hb₂ := mul_le_mul_of_nonneg_right hb₀ (abs_nonneg γ)
      have hp₀ := mul_nonneg ha (mul_nonneg (abs_nonneg C₀) (mul_nonneg (abs_nonneg γ) hz.le))
      have hp₁ := mul_nonneg ha (mul_nonneg (abs_nonneg C₁) hz.le)
      nlinarith only [hb₁, h₂, hb₂, hp₀, hp₁]

end Phi44.Proofs
