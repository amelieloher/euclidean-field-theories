module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The radial integrals of one pair of spins

Paper `paper/phi44eps.tex`, lines 4915–4935 (e.magn.polar). In polar coordinates with `z = r²` the weight of one site is `r^{2n+1} exp(G q r²/2 - (G/4)(1 - τ/2) r⁴)`, where `τ ∈ [0,1]` depends on the angle only.

* `radial_byParts`: integration by parts in `r`.
* `radial_ge_tau`, `radial_ge_large`: the mean of `r² - q` is at least `qτ/2`, and at least `q/200` if `n ≥ q²G/80`.
* `radial_growth`: the integral grows at least by the factor `exp(G q²/16)` between `τ = 1/4` and `τ = 3/4`. Here `exp` is bounded below by a tangent, so no derivative in `τ` is needed.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.MassDerivative

/-- The radial weight `exp(G q r²/2 - (G/4)(1 - τ/2) r⁴)`. -/
@[expose] noncomputable def radWeight (G q τ r : ℝ) : ℝ := Real.exp (G * q / 2 * r ^ 2 - G / 4 * (1 - τ / 2) * r ^ 4)

/-- The radial moment of order `k`. -/
@[expose] noncomputable def radMoment (G q : ℝ) (k : ℕ) (τ : ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), r ^ k * radWeight G q τ r

variable {G q τ : ℝ}

theorem continuous_radWeight (G q τ : ℝ) : Continuous (radWeight G q τ) := by
  unfold radWeight
  fun_prop

theorem radWeight_pos (G q τ r : ℝ) : 0 < radWeight G q τ r := Real.exp_pos _

/-- The weight is at most a Gaussian, uniformly for `τ ≤ 1`. -/
theorem radWeight_le (hG : 0 < G) (hτ : τ ≤ 1) (r : ℝ) : radWeight G q τ r ≤ Real.exp ((G * q / 2 + 1) ^ 2 * (2 / G)) * Real.exp (-1 * r ^ 2) := by
  rw [radWeight, ← Real.exp_add, Real.exp_le_exp]
  have h1 : 0 ≤ G / 8 * (r ^ 2 - 4 / G * (G * q / 2 + 1)) ^ 2 := by positivity
  have h2 : G / 8 * (r ^ 2 - 4 / G * (G * q / 2 + 1)) ^ 2 = G / 8 * r ^ 4 - (G * q / 2 + 1) * r ^ 2 + (G * q / 2 + 1) ^ 2 * (2 / G) := by
    field_simp
    ring
  have h3 : 0 ≤ G * (1 - τ) * r ^ 4 := mul_nonneg (mul_nonneg hG.le (sub_nonneg.2 hτ)) (by positivity)
  linarith only [h1, h2, h3]

theorem integrableOn_gauss (k : ℕ) : IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-1 * r ^ 2)) (Ioi 0) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq one_pos (s := (k : ℝ)) (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  simpa only [Real.rpow_natCast] using h.integrableOn (s := Ioi 0)

theorem integrableOn_radMoment (hG : 0 < G) (hτ : τ ≤ 1) (k : ℕ) : IntegrableOn (fun r => r ^ k * radWeight G q τ r) (Ioi 0) := by
  refine ((integrableOn_gauss k).const_mul (Real.exp ((G * q / 2 + 1) ^ 2 * (2 / G)))).mono' (by have := continuous_radWeight G q τ; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r ^ k := pow_nonneg (le_of_lt hr) k
  rw [Real.norm_of_nonneg (mul_nonneg hr0 (radWeight_pos _ _ _ _).le)]
  exact (mul_le_mul_of_nonneg_left (radWeight_le hG hτ r) hr0).trans_eq (by ring)

theorem radMoment_nonneg (G q : ℝ) (k : ℕ) (τ : ℝ) : 0 ≤ radMoment G q k τ :=
  setIntegral_nonneg measurableSet_Ioi fun _ hr => mul_nonneg (pow_nonneg (le_of_lt hr) k) (radWeight_pos _ _ _ _).le

/-- Integration by parts in `r`. -/
theorem radial_byParts (hG : 0 < G) (hτ : τ ≤ 1) (m : ℕ) :
    2 * (m + 1) * radMoment G q (2 * m + 1) τ + G * q * radMoment G q (2 * m + 3) τ - G * (1 - τ / 2) * radMoment G q (2 * m + 5) τ = 0 := by
  have i1 := (integrableOn_radMoment (q := q) hG hτ (2 * m + 1)).const_mul (2 * (m + 1) : ℝ)
  have i2 := (integrableOn_radMoment (q := q) hG hτ (2 * m + 3)).const_mul (G * q)
  have i3 := (integrableOn_radMoment (q := q) hG hτ (2 * m + 5)).const_mul (G * (1 - τ / 2))
  have hd (r : ℝ) : HasDerivAt (fun r => r ^ (2 * m + 2) * radWeight G q τ r)
      (2 * (m + 1) * (r ^ (2 * m + 1) * radWeight G q τ r) + G * q * (r ^ (2 * m + 3) * radWeight G q τ r) - G * (1 - τ / 2) * (r ^ (2 * m + 5) * radWeight G q τ r)) r := by
    have h1 := hasDerivAt_pow (2 * m + 2) r
    have h2 : HasDerivAt (fun r => G * q / 2 * r ^ 2 - G / 4 * (1 - τ / 2) * r ^ 4) (G * q / 2 * (2 * r) - G / 4 * (1 - τ / 2) * (4 * r ^ 3)) r := by
      have h3 := ((hasDerivAt_pow 2 r).const_mul (G * q / 2)).sub ((hasDerivAt_pow 4 r).const_mul (G / 4 * (1 - τ / 2)))
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h3
      exact h3
    refine (h1.mul h2.exp).congr_deriv ?_
    simp only [radWeight, Nat.add_succ_sub_one]
    push_cast
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt (fun r _ => hd r) ((i1.add i2).sub i3)
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun r _ => hd r) ((i1.add i2).sub i3) (integrableOn_radMoment hG hτ (2 * m + 2)))
  have h1 := integral_sub (i1.add i2) i3
  have h2 := integral_add i1 i2
  simp only [Pi.add_apply] at h1
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul] at h
  simpa [radMoment] using h

/-- The mean of `r² - q` is at least `q τ/2`. -/
theorem radial_ge_tau (hG : 0 < G) (h0 : 0 ≤ τ) (hτ : τ ≤ 1) (m : ℕ) :
    q / 2 * τ * radMoment G q (2 * m + 3) τ ≤ radMoment G q (2 * m + 5) τ - q * radMoment G q (2 * m + 3) τ := by
  have h := radial_byParts (q := q) hG hτ m
  have hA := radMoment_nonneg G q (2 * m + 1) τ
  have hI := radMoment_nonneg G q (2 * m + 3) τ
  have hB := radMoment_nonneg G q (2 * m + 5) τ
  generalize radMoment G q (2 * m + 1) τ = A at *
  generalize radMoment G q (2 * m + 3) τ = I at *
  generalize radMoment G q (2 * m + 5) τ = B at *
  have h1 : 0 ≤ 2 * ((m : ℝ) + 1) * A := by positivity
  have h2 : 0 ≤ G * (B - q * I - τ / 2 * B) := by linarith only [h, h1]
  have h3 : 0 ≤ B - q * I - τ / 2 * B := nonneg_of_mul_nonneg_right h2 hG
  have h4 : 0 ≤ τ / 2 * B := by positivity
  have h5 : q * I ≤ B := by linarith only [h3, h4]
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ τ / 2)
  linarith only [h3, h6]

/-- The tangent of `1/z` at `z = q`: the moments of order `-2`, `0`, `2`. -/
private theorem radial_tangent (hG : 0 < G) (hτ : τ ≤ 1) (m : ℕ) :
    2 * q * radMoment G q (2 * m + 3) τ ≤ q ^ 2 * radMoment G q (2 * m + 1) τ + radMoment G q (2 * m + 5) τ := by
  have i1 := (integrableOn_radMoment (q := q) hG hτ (2 * m + 1)).const_mul (q ^ 2)
  have i2 := (integrableOn_radMoment (q := q) hG hτ (2 * m + 3)).const_mul (2 * q)
  have i3 := integrableOn_radMoment (q := q) hG hτ (2 * m + 5)
  rw [radMoment, radMoment, radMoment, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i3]
  refine setIntegral_mono_on i2 (i1.add i3) measurableSet_Ioi fun r hr => ?_
  have h : 0 ≤ r ^ (2 * m + 1) * (r ^ 2 - q) ^ 2 * radWeight G q τ r :=
    mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) _) (sq_nonneg _)) (radWeight_pos _ _ _ _).le
  have e : r ^ (2 * m + 1) * (r ^ 2 - q) ^ 2 * radWeight G q τ r =
      q ^ 2 * (r ^ (2 * m + 1) * radWeight G q τ r) + r ^ (2 * m + 5) * radWeight G q τ r - 2 * q * (r ^ (2 * m + 3) * radWeight G q τ r) := by ring
  linarith only [h, e]

/-- For large powers the mean of `r² - q` is at least `q/200`. -/
theorem radial_ge_large (hG : 0 < G) (hq : 0 < q) (h0 : 0 ≤ τ) (hτ : τ ≤ 1) {m : ℕ} (hm : q ^ 2 * G / 80 ≤ m + 1) :
    q / 200 * radMoment G q (2 * m + 3) τ ≤ radMoment G q (2 * m + 5) τ - q * radMoment G q (2 * m + 3) τ := by
  have h := radial_byParts (q := q) hG hτ m
  have ht := radial_tangent (q := q) hG hτ m
  have hA := radMoment_nonneg G q (2 * m + 1) τ
  have hI := radMoment_nonneg G q (2 * m + 3) τ
  have hB := radMoment_nonneg G q (2 * m + 5) τ
  generalize radMoment G q (2 * m + 1) τ = A at *
  generalize radMoment G q (2 * m + 3) τ = I at *
  generalize radMoment G q (2 * m + 5) τ = B at *
  have h1 := mul_le_mul_of_nonneg_right hm hA
  have h2 : 0 ≤ G * τ / 2 * B := by positivity
  have h3 : 0 ≤ G * (B - q * I - q ^ 2 / 40 * A) := by linarith only [h, h1, h2]
  have h4 : 0 ≤ B - q * I - q ^ 2 / 40 * A := nonneg_of_mul_nonneg_right h3 hG
  have h5 : 0 ≤ q * I := by positivity
  linarith only [h4, ht, h5]

/-- Between `τ = 1/4` and `τ = 3/4` the integral grows at least by the factor `exp(G q²/16)`. -/
theorem radial_growth (hG : 0 < G) (hq : 0 < q) (m : ℕ) (hτ : 3 / 4 ≤ τ) (hτ1 : τ ≤ 1) :
    Real.exp (G * q ^ 2 / 16) * radMoment G q (2 * m + 3) (1 / 4) ≤ radMoment G q (2 * m + 3) τ := by
  have h14 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have i1 := integrableOn_radMoment (q := q) hG h14 (2 * m + 3)
  have i2 := integrableOn_radMoment (q := q) hG h14 (2 * m + 5)
  have h1 := radial_ge_tau (q := q) hG (by norm_num : (0 : ℝ) ≤ 1 / 4) h14 m
  have hI := radMoment_nonneg G q (2 * m + 3) (1 / 4)
  have h2 : 0 ≤ G * q / 8 * (radMoment G q (2 * m + 5) (1 / 4) - q * radMoment G q (2 * m + 3) (1 / 4)) :=
    mul_nonneg (by positivity) (le_trans (by positivity) h1)
  have h3 : radMoment G q (2 * m + 3) (1 / 4) + G * q / 8 * (radMoment G q (2 * m + 5) (1 / 4) - q * radMoment G q (2 * m + 3) (1 / 4)) =
      ∫ r in Ioi (0 : ℝ), (r ^ (2 * m + 3) * radWeight G q (1 / 4) r +
        G * q / 8 * (r ^ (2 * m + 5) * radWeight G q (1 / 4) r - q * (r ^ (2 * m + 3) * radWeight G q (1 / 4) r))) := by
    have k1 := integral_add i1 ((i2.sub (i1.const_mul q)).const_mul (G * q / 8))
    have k2 := integral_sub i2 (i1.const_mul q)
    simp only [Pi.sub_apply] at k1
    rw [k1, integral_const_mul, k2, integral_const_mul]
    rfl
  calc _ ≤ Real.exp (G * q ^ 2 / 16) * (radMoment G q (2 * m + 3) (1 / 4) +
        G * q / 8 * (radMoment G q (2 * m + 5) (1 / 4) - q * radMoment G q (2 * m + 3) (1 / 4))) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h2) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [h3, ← integral_const_mul]
      refine setIntegral_mono_on ((i1.add ((i2.sub (i1.const_mul q)).const_mul _)).const_mul _) (integrableOn_radMoment hG hτ1 _) measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 ≤ r ^ (2 * m + 3) := pow_nonneg (le_of_lt hr) _
      have e1 : 1 + G * q / 8 * (r ^ 2 - q) ≤ Real.exp (G * q / 8 * (r ^ 2 - q)) := by
        have := Real.add_one_le_exp (G * q / 8 * (r ^ 2 - q))
        linarith only [this]
      have e2 : Real.exp (G * q ^ 2 / 16) * (Real.exp (G * q / 8 * (r ^ 2 - q)) * radWeight G q (1 / 4) r) ≤ radWeight G q τ r := by
        rw [radWeight, radWeight, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have k1 : 0 ≤ G / 16 * (r ^ 2 - q) ^ 2 := by positivity
        have k2 : 0 ≤ G / 8 * (τ - 3 / 4) * r ^ 4 := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hτ)) (by positivity)
        linarith only [k1, k2]
      have e3 := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (Real.exp_pos (G * q ^ 2 / 16)).le hr0) (radWeight_pos G q (1 / 4) r).le)
      have e4 := mul_le_mul_of_nonneg_left e2 hr0
      refine le_trans (le_of_eq ?_) (e3.trans ((le_of_eq ?_).trans e4))
      · ring
      · ring

/-- The integral increases with `τ`. -/
theorem radMoment_mono (hG : 0 < G) {τ' : ℝ} (h : τ ≤ τ') (hτ' : τ' ≤ 1) (k : ℕ) : radMoment G q k τ ≤ radMoment G q k τ' := by
  refine setIntegral_mono_on (integrableOn_radMoment hG (h.trans hτ') k) (integrableOn_radMoment hG hτ' k) measurableSet_Ioi fun r hr => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (le_of_lt hr) _)
  have k2 : 0 ≤ G / 8 * (τ' - τ) * r ^ 4 := mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h)) (by positivity)
  linarith only [k2]

end Phi44Eps.Proofs.MassDerivative
