module

public import SigmaModel.Statements.Point.Heat
public import SigmaModel.Proofs.Point.Early.Scales
public import SigmaModel.Proofs.Point.Early.IntervalBound
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import Mathlib.Probability.Moments.IntegrableExpMul

/-! # PointEarly, l.point.early (L7730–L7791).
The exponential in L7779 absorbs the polynomial stiffness loss and the length
ratio, yielding a uniform majorant on the entire diffusion time interval. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open PointEarlyTools

private theorem polynomial_exp_bound {p u r d : ℝ} (hp : 0 ≤ p)
    (hu : 0 < u) (hur : u ≤ r) (hrd : r ≤ d) :
    (r / u) ^ p * Real.exp (-d / u) ≤ (p / (1 / 2 : ℝ)) ^ p *
      Real.exp (-(1 / 2 : ℝ) * d / r) := by
  have hr := hu.trans_le hur
  have hd : 0 ≤ d := (hr.trans_le hrd).le
  have hv : 0 ≤ r / u := by positivity
  have hvd : r / u ≤ d / u := div_le_div_of_nonneg_right hrd hu.le
  have hdr : d / r ≤ d / u := div_le_div_of_nonneg_left hd hu hur
  have hpow := ProbabilityTheory.rpow_abs_le_mul_exp_abs (r / u) hp
    (t := 1 / 2) (by norm_num)
  rw [abs_of_nonneg hv, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hpow
  calc
    _ ≤ ((p / (1 / 2 : ℝ)) ^ p * Real.exp ((1 / 2 : ℝ) * (r / u))) *
        Real.exp (-d / u) := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = (p / (1 / 2 : ℝ)) ^ p *
        Real.exp ((1 / 2 : ℝ) * (r / u) - d / u) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      rw [mul_div_assoc]
      linarith

private theorem gradient_time (n l : ℕ) {β r B : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hB : 0 < B) :
    pointGradientScale n l β r B ^ 2 * pointTime β r =
      (B / β) ^ harmonicExponent n l / B := by
  rw [gradientScale_sq n l hβ hB, pointTime, Real.rpow_sub (div_pos hB hβ), Real.rpow_one]
  field_simp

private theorem corr_continuous {R n : ℕ} [NeZero R] {β : ℝ} (hn : 3 ≤ n)
    (hβ : 0 < β) (hR : 3 ≤ R) (l : ℕ) (x y : Site R R) :
    Continuous (fun t => corrHarmonic (torusLaw β R R n) l t x y) := by
  let μ := torusLaw β R R n
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  have hc := (ModelHeatSemigroup.proof μ hcl).1
  unfold corrHarmonic
  apply continuous_finsetSum
  intro i _
  exact Complex.continuous_re.comp (continuous_const.inner (hc (harmonicL2 μ l y i)))

theorem PointEarly.proof_of (hderiv : PointEarlyDerivative.Stmt) : PointEarly.Stmt := by
  intro n hn a ha l hl
  obtain ⟨C, B₀, hC, hB₀, hD⟩ := hderiv n hn a ha l hl
  let p := harmonicExponent n l
  let A := C * (n : ℝ) ^ (p - 1) * ((p + 1) / (1 / 2 : ℝ)) ^ (p + 1)
  have hp : 0 ≤ p - 1 := exponent_sub_one_nonneg hn hl
  have hp' : 0 < p + 1 := by linarith
  have hA : 0 < A := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp only [A]
    positivity
  refine ⟨1 / 2, A, B₀, by norm_num, hA, hB₀, ?_⟩
  intro β r B hB hBB R _ hR hperiod x y hxy
  let μ := torusLaw β R R n
  let F := fun t => corrHarmonic μ l t x y
  let T := pointTime β r
  let d : ℝ := siteDist x y
  let K := A * pointGradientScale n l β r B ^ 2 * Real.exp (-(1 / 2 : ℝ) * d / r)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hBp : 0 < B := zero_lt_one.trans_le (hB₀.trans hBB)
  have hβ := hBp.trans_le (hB.le hn)
  have hr := zero_lt_one.trans_le hB.1
  have hT : 0 ≤ T := by dsimp only [T, pointTime]; positivity
  have hd (t : ℝ) (ht : t ∈ Set.Ioc 0 T) :
      DifferentiableAt ℝ F t ∧ |deriv F t| ≤ K := by
    let u := pointLength β t
    have hu : 1 ≤ u := le_max_left _ _
    have hu0 := zero_lt_one.trans_le hu
    have hur : u ≤ r := pointLength_le hβ hB.1 ht.2
    obtain ⟨b, hb, hBb⟩ := shorter_remaining hn hB hu hur
    obtain ⟨v, hv, hvb⟩ := hD β t b ht.1 hb (hBB.trans hBb) R hR hperiod x y
    refine ⟨hv.differentiableAt, ?_⟩
    rw [hv.deriv]
    have hscale := gradientScale_compare hn hl hB hb (hB₀.trans hBB) hur
    have hpoly := polynomial_exp_bound hp'.le hu0 hur hxy
    calc
      _ ≤ C * pointGradientScale n l β u b ^ 2 * Real.exp (-d / u) := hvb
      _ ≤ C * ((n : ℝ) ^ (p - 1) * (r / u) ^ (p + 1) *
          pointGradientScale n l β r B ^ 2) * Real.exp (-d / u) := by
        gcongr
      _ = C * (n : ℝ) ^ (p - 1) * pointGradientScale n l β r B ^ 2 *
          ((r / u) ^ (p + 1) * Real.exp (-d / u)) := by ring
      _ ≤ C * (n : ℝ) ^ (p - 1) * pointGradientScale n l β r B ^ 2 *
          (((p + 1) / (1 / 2 : ℝ)) ^ (p + 1) *
            Real.exp (-(1 / 2 : ℝ) * d / r)) := by gcongr
      _ = K := by dsimp only [K, A]; ring
  have hc : Continuous F := corr_continuous hn hβ hR l x y
  have h := interval_derivative_bound hT hK hc.continuousOn hd
  have hbound : K * (T - 0) =
      A / B * (B / β) ^ p * Real.exp (-(1 / 2 : ℝ) * d / r) := by
    dsimp only [K, T, p]
    rw [sub_zero]
    calc
      _ = A * (pointGradientScale n l β r B ^ 2 * pointTime β r) *
          Real.exp (-(1 / 2 : ℝ) * d / r) := by ring
      _ = _ := by rw [gradient_time n l hβ hr hBp]; ring
  rw [hbound] at h
  exact h

end SigmaModel
