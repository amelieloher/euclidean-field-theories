module

public import Phi44.Proofs.S1314.Cubic.ScoreEnvelope
public import Phi44.Defs.S8b.Waves

/-!
# Uniform coordinate estimates for the nonlinear score

The expansion and the localized quartic bound give the three
coordinate derivative estimates needed in line 4812.
-/

open Matrix Finset Real
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem envelope3_flip (r : ℝ) (i j k : TorusSite N) (φ : TorusField N) :
    envGrowth r 1 ![j, i, k] φ = envGrowth r 1 ![k, i, j] φ := by
  unfold envGrowth
  refine sum_congr rfl fun x _ => ?_
  rw [show (∑ a : Fin 3, torusDist x (![j, i, k] a)) = ∑ a : Fin 3, torusDist x (![k, i, j] a) by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change torusDist x j + torusDist x i + torusDist x k = torusDist x k + torusDist x i + torusDist x j
    abel]

private theorem envelope4_flip (r : ℝ) (i j k l : TorusSite N) (φ : TorusField N) :
    envGrowth r 1 ![l, j, i, k] φ = envGrowth r 1 ![k, i, j, l] φ := by
  unfold envGrowth
  refine sum_congr rfl fun x _ => ?_
  rw [show (∑ a : Fin 4, torusDist x (![l, j, i, k] a)) = ∑ a : Fin 4, torusDist x (![k, i, j, l] a) by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change torusDist x l + torusDist x j + torusDist x i + torusDist x k =
      torusDist x k + torusDist x i + torusDist x j + torusDist x l
    abel]

/-- The order-one through order-three score bounds of line 4812.
The bounds are given in terms of the uniform expansion and profile
constants, with their dependence on the coupling displayed. -/
public theorem cubic_score_envelope {b : ℕ} [NeZero b] (m : ℕ)
    {ν t g ϱ c P B R : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hc : 0 < c) (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H) (hC : (refCov b m N ν t).PosDef)
    (hess : ∀ (φ : TorusField N) (i j : TorusSite N),
      |hessian H φ i j - (refCov b m N ν t)⁻¹ i j| ≤ B * g * envGrowth ϱ 1 ![i, j] φ)
    (hrest : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → DerivBound ϱ n (expandRemainder b m N ν t g H) (R * g ^ 2))
    (hJ : ∀ (x : TorusSite (b ^ m * N)) y, |condMean b 0 m N ν t x y| ≤
      P / ((b : ℝ) ^ m) * exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m))
    {r : ℝ} (hrϱ : r ≤ ϱ) (hrc : r ≤ c / 16) (φ : TorusField N)
    (i j k l : TorusSite N) :
    let Ξ := cubicScore (refCov b m N ν t)⁻¹ H
    let E := B + R + 24 * (P ^ 4 * (2 * (1 + 8 / c)) ^ 4)
    |sitePartial i (Ξ k) φ| ≤ E * g * envGrowth r 1 ![i, k] φ ∧
    |sitePartial j (sitePartial i (Ξ k)) φ| ≤ E * g * envGrowth r 1 ![k, i, j] φ ∧
    |sitePartial l (sitePartial j (sitePartial i (Ξ k))) φ| ≤
      E * g * envGrowth r 1 ![k, i, j, l] φ := by
  intro Ξ E
  let V := P ^ 4 * (2 * (1 + 8 / c)) ^ 4
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hA : ((refCov b m N ν t)⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posDef_inv_iff.mpr hC).isHermitian.eq
  have hs : NeZero (b ^ m) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  let J : Matrix (TorusSite (b ^ m * N)) (TorusSite N) ℝ := condMean b 0 m N ν t
  have hJ' (x : TorusSite (b ^ m * N)) (y : TorusSite N) :
      |J x y| ≤ P / ((b ^ m : ℕ) : ℝ) * exp (-c * torusDist x (scaleSite (b ^ m) y) / ((b ^ m : ℕ) : ℝ)) := by
    simpa only [J, Nat.cast_pow] using hJ x y
  obtain ⟨hp₃, hp₄⟩ := cubic_quartic_profile_bounds hc hP J hJ' k i j l φ
  obtain ⟨hq₃, hq₄⟩ := cubic_quartic_partials (b := b) m ν t g k i j l φ
  have hν' : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hνsq : ν ^ 2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hν.2) (show 0 ≤ 2 + ν by positivity)]
  have hmul : 6 * ν ^ 2 * g ≤ 24 * g := by nlinarith only [mul_le_mul_of_nonneg_right hνsq hg]
  have henv {n : ℕ} (a : Fin n → TorusSite N) : 0 ≤ envGrowth r 1 a φ := by
    unfold envGrowth
    exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by simp) (exp_nonneg _))
      (sum_nonneg fun _ _ => exp_nonneg _)
  have he {n : ℕ} (a : Fin n → TorusSite N) :
      R * g ^ 2 * envGrowth ϱ 1 a φ ≤ R * g * envGrowth r 1 a φ := by
    refine (mul_le_mul_of_nonneg_left (envGrowth_antitone_rate hrϱ (by simp) a φ) (by positivity)).trans ?_
    have hG : g ^ 2 ≤ g := by nlinarith only [mul_nonneg hg (sub_nonneg.mpr hg₁)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hR) (henv a)
  have hq {n : ℕ} (a : Fin n → TorusSite N) {x : ℝ}
      (hx : |x| ≤ V * envGrowth (c / 16) 1 a φ) :
      |6 * ν ^ 2 * g * x| ≤ 24 * g * (V * envGrowth r 1 a φ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * ν ^ 2 * g)]
    exact mul_le_mul hmul (hx.trans (mul_le_mul_of_nonneg_left
      (envGrowth_antitone_rate hrc (by simp) a φ) hV)) (abs_nonneg _) (by positivity)
  have hcomb {n : ℕ} (a : Fin n → TorusSite N) :
      R * g * envGrowth r 1 a φ + 24 * g * (V * envGrowth r 1 a φ) ≤ E * g * envGrowth r 1 a φ := by
    dsimp only [E, V]
    nlinarith only [mul_nonneg (mul_nonneg hB hg) (henv a)]
  refine ⟨?_, ?_, ?_⟩
  · rw [cubic_score_first hA hH]
    exact (hess φ i k).trans ((mul_le_mul_of_nonneg_left
      (envGrowth_antitone_rate hrϱ (by simp) ![i, k] φ) (mul_nonneg hB hg)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp only [E]; linarith only [hR, hV]) hg) (henv _)))
  · rw [(cubic_score_higher m hC hH i j k l φ).1, hq₃]
    refine (abs_add_le ..).trans ((add_le_add
      ((hrest 3 (by decide) (by decide) φ ![j, i, k]).trans (he _))
      (hq ![k, i, j] hp₃)).trans ?_)
    rw [envelope3_flip]
    exact hcomb _
  · rw [(cubic_score_higher m hC hH i j k l φ).2, hq₄]
    refine (abs_add_le ..).trans ((add_le_add
      ((hrest 4 (by decide) (by decide) φ ![l, j, i, k]).trans (he _))
      (hq ![k, i, j, l] hp₄)).trans ?_)
    rw [envelope4_flip]
    exact hcomb _

end Phi44.Proofs
