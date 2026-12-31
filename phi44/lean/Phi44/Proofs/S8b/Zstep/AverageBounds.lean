module

public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.S8b.Zstep.GaussianMoments
import Phi44.Proofs.S8b.Zstep.Remainder

/-! # Gaussian averages of error envelopes and the mass coefficient -/

open MeasureTheory

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

private theorem zstep_avg_envGrowth_le {r ν t V : ℝ} (hr : 0 < r)
    (hC : (refCov b m N ν t).PosDef) (hV : ∀ u, refCov b m N ν t u u ≤ V)
    {k : ℕ} (xs : Fin k → TorusSite N) :
    Integrable (envGrowth r 1 xs) (refLaw b m N ν t) ∧
      (∫ φ, envGrowth r 1 xs φ ∂refLaw b m N ν t) ≤
        (2 * Real.exp (V / 2) * (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) * env r 1 xs := by
  let μ := refLaw b m N ν t
  let w (y : TorusSite N) := Real.exp (-r * ∑ i, torusDist y (xs i))
  let p (y u : TorusSite N) := Real.exp (-r * torusDist y u)
  let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
  let A := 2 * Real.exp (V / 2)
  have he (u : TorusSite N) : Integrable (fun φ => Real.exp |φ u|) μ ∧
      (∫ φ, Real.exp |φ u| ∂μ) ≤ A := by
    simpa only [one_mul, one_pow, mul_one] using zstep_refLaw_site_exp_abs (q := 1) hC u (hV u)
  have hform : envGrowth r 1 xs =
      fun φ => ∑ y, w y * ∑ u, p y u * Real.exp |φ u| := by
    funext φ
    simp only [envGrowth, w, p, Real.exp_add, Pi.one_apply, one_mul]
  have hinner (y : TorusSite N) :
      Integrable (fun φ => ∑ u, p y u * Real.exp |φ u|) μ :=
    integrable_finsetSum _ fun u _ => ((he u).1).const_mul _
  have hrow (y : TorusSite N) : (∫ φ, ∑ u, p y u * Real.exp |φ u| ∂μ) ≤ A * W := by
    rw [integral_finsetSum _ (fun u _ => ((he u).1).const_mul _)]
    simp_rw [integral_const_mul]
    calc
      _ ≤ ∑ u, p y u * A := Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (he u).2 (Real.exp_nonneg _)
      _ = A * ∑ u, p y u := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ A * W := mul_le_mul_of_nonneg_left (zstep_sum_exp_dist_le hr y) (by positivity)
  rw [hform]
  refine ⟨integrable_finsetSum _ fun y _ => (hinner y).const_mul _, ?_⟩
  rw [integral_finsetSum _ (fun y _ => (hinner y).const_mul _)]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∑ y, w y * (A * W) := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hrow y) (Real.exp_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]; simp only [env, w, Pi.one_apply, one_mul]; rfl

/-- An order-two field-derivative envelope controls its Gaussian average at
the same spatial rate, using a uniform bound on the site variances. -/
public theorem zstep_avg_hessian_bound {r ν t V L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hC : (refCov b m N ν t).PosDef) (hV : ∀ u, refCov b m N ν t u u ≤ V)
    {H : TorusField N → ℝ} (h₂ : DerivBound r 2 H L)
    (hI : ∀ x y, Integrable (fun φ => hessian H φ x y) (refLaw b m N ν t))
    (x y : TorusSite N) :
    |refAvgHessian b m N ν t H x y| ≤
      L * (2 * Real.exp (V / 2) * (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) * env r 1 ![x, y] := by
  obtain ⟨hi, hbound⟩ := zstep_avg_envGrowth_le hr hC hV ![x, y]
  change |∫ φ, hessian H φ x y ∂refLaw b m N ν t| ≤ _
  refine abs_integral_le_integral_abs.trans ((integral_mono (hI x y).abs (hi.const_mul L)
    (fun φ => h₂ φ ![x, y])).trans ?_)
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound hL

/-- A double-rate bound also bounds the total, without a factor depending on
the side of the torus. -/
public theorem zstep_matrixTotal_le_of_env {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {F : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hF : ∀ x y, |F x y| ≤ L * env (2 * r) 1 ![x, y]) :
    |matrixTotal F| ≤ L * ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 := by
  unfold matrixTotal
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (zstep_weighted_env_le hr (0 : TorusSite N)) hL
  rw [Finset.mul_sum] at h
  refine (Finset.sum_le_sum (fun y _ => (hF 0 y).trans ?_)).trans h
  apply mul_le_mul_of_nonneg_left _ hL
  apply le_mul_of_one_le_left
  · exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity
  · exact Real.one_le_exp (mul_nonneg hr.le (Real.sqrt_nonneg _))

/-- The nonzero Wick total and the double-rate envelope bound the coefficient
of the quadratic drift uniformly as the coupling tends to zero. -/
public theorem zstep_beta_le_of_total {b : ℕ} [NeZero b] {x β T B q : ℝ}
    (hx : 0 < x) (hT : 1 / 9 ≤ T)
    (hWick : q = 1 / 3 * (b : ℝ) ^ 2 * x * β * T) (hq : |q| ≤ B * x) :
    |β| ≤ 27 * B := by
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  rw [hWick, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / 3),
    abs_of_nonneg (sq_nonneg _), abs_of_pos hx, abs_of_nonneg (by linarith : 0 ≤ T)] at hq
  have hcoef : (1 : ℝ) / 27 ≤ 1 / 3 * (b : ℝ) ^ 2 * T := by
    have hs : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb₁
    have hh := mul_le_mul hs hT (by norm_num : (0 : ℝ) ≤ 1 / 9) (sq_nonneg (b : ℝ))
    linarith
  have habs : (1 / 3 * (b : ℝ) ^ 2 * T) * |β| ≤ B := by
    apply le_of_mul_le_mul_right _ hx
    convert hq using 1
    ring
  have hh := (mul_le_mul_of_nonneg_right hcoef (abs_nonneg β)).trans habs
  linarith

/-- The order-two cumulant bound and the Wick identity give a uniform bound
on the coefficient in the adjacent-coupling comparison. -/
public theorem zstep_beta_of_covariance {r ν t V L g β : ℝ} (hr : 0 < r)
    (hL : 0 ≤ L) (hg : 0 < g) (hC : (refCov b m N ν t).PosDef)
    (hV : ∀ u, refCov b m N ν t u u ≤ V)
    (hT : 1 / 9 ≤ matrixTotal (refInvDerivT b m N ν t))
    {F : TorusField N → ℝ} (h₂ : DerivBound (2 * r) 2 F (L * g))
    (hI : ∀ x y, Integrable (fun φ => hessian F φ x y) (refLaw b m N ν t))
    (hWick : matrixTotal (refAvgHessian b m N ν t F) =
      1 / 3 * (b : ℝ) ^ 2 * g * β * matrixTotal (refInvDerivT b m N ν t)) :
    let W := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
    let W₂ := (2 * (1 - Real.exp (-r))⁻¹) ^ 4
    |β| ≤ 27 * (L * (2 * Real.exp (V / 2) * W₂) * W ^ 2) := by
  dsimp only
  apply zstep_beta_le_of_total hg hT hWick
  let W₂ := (2 * (1 - Real.exp (-r))⁻¹) ^ 4
  let P := 2 * Real.exp (V / 2) * W₂
  have hp : 0 ≤ P := by dsimp [P, W₂]; positivity
  have hP (x y : TorusSite N) :
      |refAvgHessian b m N ν t F x y| ≤ (L * P * g) * env (2 * r) 1 ![x, y] := by
    have hh := zstep_avg_hessian_bound (show 0 < 2 * r by positivity) (mul_nonneg hL hg.le)
      hC hV h₂ hI x y
    rw [show -(2 * r / 2) = -r by ring] at hh
    convert hh using 1
    unfold P W₂
    ring
  convert zstep_matrixTotal_le_of_env hr (show 0 ≤ L * P * g by positivity) hP using 1
  unfold P W₂
  ring

end Phi44.Proofs
