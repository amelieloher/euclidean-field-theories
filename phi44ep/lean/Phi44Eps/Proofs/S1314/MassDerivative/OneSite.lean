module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Phi44Eps.Proofs.S1314.MassDerivative.Radial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The inequality for the two spins of one site

Paper `paper/phi44eps.tex`, lines 4905–4937 (e.magn.site). For all powers `2i`, `2j ≥ 2` and all `G > 0`, `q > 0` the mean of `x² + y²` for the density
`(x+y)^{2i} (x-y)^{2j} exp(½ G q (x² + y²) - ¼ G (x⁴ + y⁴))` is at least `(1 + 1/200) q` (`oneSite_nonneg`). The constant is absolute, and no lower bound of `G` is needed. In polar coordinates
`(x ± y)² = r² (1 ± σ)` and `x⁴ + y⁴ = r⁴ (1 - σ²/2)` with `σ = sin 2ϑ`, so the angle is that of the paper up to a rotation by `π/4`, and `τ = σ²`.

If `i + j ≥ q²G/80`, the mean at every fixed angle is large enough. Otherwise the angles with `τ < 1/4` are compared with an interval of angles with `τ ≥ 3/4`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.MassDerivative

/-- `σ = sin 2ϑ`. -/
private noncomputable def dbl (θ : ℝ) : ℝ := 2 * Real.sin θ * Real.cos θ

private theorem abs_dbl_le (θ : ℝ) : |dbl θ| ≤ 1 := by
  rw [dbl, ← Real.sin_two_mul]
  exact Real.abs_sin_le_one _

private theorem dbl_sq_le (θ : ℝ) : dbl θ ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_dbl_le θ)

/-- The factor `(1+σ)^i (1-σ)^j`. -/
private noncomputable def ang (i j : ℕ) (θ : ℝ) : ℝ := (1 + dbl θ) ^ i * (1 - dbl θ) ^ j

private theorem continuous_dbl : Continuous dbl := by
  unfold dbl
  fun_prop

private theorem continuous_ang (i j : ℕ) : Continuous (ang i j) := by
  have := continuous_dbl
  unfold ang
  fun_prop

private theorem ang_nonneg (i j : ℕ) (θ : ℝ) : 0 ≤ ang i j θ := by
  have h := abs_le.1 (abs_dbl_le θ)
  exact mul_nonneg (pow_nonneg (by linarith only [h.1]) i) (pow_nonneg (by linarith only [h.2]) j)

private theorem ang_le (i j : ℕ) (θ : ℝ) : ang i j θ ≤ 2 ^ (i + j) := by
  have h := abs_le.1 (abs_dbl_le θ)
  rw [ang, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith only [h.1]) (by linarith only [h.2]) i) (pow_le_pow_left₀ (by linarith only [h.2]) (by linarith only [h.1]) j)
    (pow_nonneg (by linarith only [h.2]) j) (by positivity)

/-- The interval of angles with `τ ≥ 3/4` on which `1 ± σ` are not small. -/
private noncomputable def window : Set ℝ := Icc (Real.pi / 4 - 1 / 4) (Real.pi / 4 - 1 / 8)

private theorem window_bounds {θ : ℝ} (hθ : θ ∈ window) : 3 / 4 ≤ dbl θ ^ 2 ∧ ∀ i j : ℕ, ((64 : ℝ) ^ (i + j))⁻¹ ≤ ang i j θ := by
  obtain ⟨h1, h2⟩ := hθ
  set x := 2 * (Real.pi / 4 - θ) with hx
  have x1 : 1 / 4 ≤ x := by linarith only [hx, h2]
  have x2 : x ≤ 1 / 2 := by linarith only [hx, h1]
  have e : dbl θ = Real.cos x := by
    rw [dbl, ← Real.sin_two_mul, ← Real.cos_pi_div_two_sub]
    congr 1
    rw [hx]
    ring
  have x0 : 0 ≤ x := by linarith only [x1]
  have hc := abs_le.1 (Real.cos_bound (x := x) (by rw [abs_of_nonneg x0]; linarith only [x2]))
  rw [abs_of_nonneg x0] at hc
  have s1 : 1 / 16 ≤ x ^ 2 := by nlinarith only [x1]
  have s2 : x ^ 2 ≤ 1 / 4 := by nlinarith only [x0, x2]
  have s3 : x ^ 4 ≤ x ^ 2 * (1 / 4) := by
    have := mul_le_mul_of_nonneg_left s2 (sq_nonneg x)
    linarith only [this]
  have c1 : 7 / 8 ≤ dbl θ := by
    rw [e]
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    linarith only [this, s2]
  have c2 : 1 / 64 ≤ 1 - dbl θ := by
    rw [e]
    linarith only [hc.2, s1, s3]
  refine ⟨by nlinarith only [c1], fun i j => ?_⟩
  rw [ang, pow_add, mul_inv, ← inv_pow, ← inv_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [c1]) i) (pow_le_pow_left₀ (by norm_num) (by linarith only [c2]) j) (by positivity)
    (pow_nonneg (by linarith only [c1]) i)

/-- `128^n ≤ exp(5n)`. -/
private theorem pow_le_exp {n : ℕ} {x : ℝ} (h : 5 * (n : ℝ) ≤ x) : (128 : ℝ) ^ n ≤ Real.exp x := by
  have h1 : (128 : ℝ) ≤ Real.exp 5 := by
    have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (le_of_lt Real.exp_one_gt_d9) 5)
  refine (pow_le_pow_left₀ (by norm_num) h1 n).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith only [h]

variable {G q : ℝ}

/-- The excess of the mean of `r²` at a fixed angle. -/
private noncomputable def excess (G q : ℝ) (m : ℕ) (τ : ℝ) : ℝ := radMoment G q (2 * m + 5) τ - 201 / 200 * q * radMoment G q (2 * m + 3) τ

private theorem excess_large (hG : 0 < G) (hq : 0 < q) {m : ℕ} (hm : q ^ 2 * G / 80 ≤ m + 1) (θ : ℝ) : 0 ≤ excess G q m (dbl θ ^ 2) := by
  have h := radial_ge_large hG hq (sq_nonneg (dbl θ)) (dbl_sq_le θ) hm
  rw [excess]
  linarith only [h]

/-- The lower bound if the powers are not large. -/
private theorem excess_small (hG : 0 < G) (hq : 0 < q) {m i j : ℕ} (hij : i + j = m + 1) (hm : (m + 1 : ℝ) ≤ q ^ 2 * G / 80) (θ : ℝ) :
    2 ^ (i + j) * radMoment G q (2 * m + 3) (1 / 4) * (-(q / 200) + window.indicator (fun _ => 3 * q / 8) θ) ≤ ang i j θ * excess G q m (dbl θ ^ 2) := by
  have hτ0 := sq_nonneg (dbl θ)
  have hτ1 := dbl_sq_le θ
  have ha0 := ang_nonneg i j θ
  have ha1 := ang_le i j θ
  have h := radial_ge_tau (q := q) hG hτ0 hτ1 m
  have hI := radMoment_nonneg G q (2 * m + 3) (dbl θ ^ 2)
  have h0 := radMoment_nonneg G q (2 * m + 3) (1 / 4)
  have h1 : ang i j θ * ((q / 2 * dbl θ ^ 2 - q / 200) * radMoment G q (2 * m + 3) (dbl θ ^ 2)) ≤ ang i j θ * excess G q m (dbl θ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ ha0
    rw [excess]
    linarith only [h]
  refine le_trans ?_ h1
  by_cases hθ : θ ∈ window
  · obtain ⟨w1, w2⟩ := window_bounds hθ
    have h2 := radial_growth hG hq m w1 hτ1
    have h3 : (128 : ℝ) ^ (i + j) ≤ Real.exp (G * q ^ 2 / 16) := pow_le_exp (by
      rw [hij]
      push_cast
      linarith only [hm])
    have h4 : 2 ^ (i + j) * radMoment G q (2 * m + 3) (1 / 4) ≤ ang i j θ * radMoment G q (2 * m + 3) (dbl θ ^ 2) := by
      calc 2 ^ (i + j) * radMoment G q (2 * m + 3) (1 / 4) = ((64 : ℝ) ^ (i + j))⁻¹ * (128 ^ (i + j) * radMoment G q (2 * m + 3) (1 / 4)) := by
            rw [← mul_assoc, ← inv_pow, ← mul_pow]
            norm_num
        _ ≤ ang i j θ * radMoment G q (2 * m + 3) (dbl θ ^ 2) :=
            mul_le_mul (w2 i j) ((mul_le_mul_of_nonneg_right h3 h0).trans h2) (by positivity) ha0
    rw [indicator_of_mem hθ]
    have h5 := mul_le_mul_of_nonneg_right h4 (by linarith only [hq] : 0 ≤ -(q / 200) + 3 * q / 8)
    refine h5.trans ?_
    have h6 : 0 ≤ ang i j θ * radMoment G q (2 * m + 3) (dbl θ ^ 2) * (q / 2 * (dbl θ ^ 2 - 3 / 4)) :=
      mul_nonneg (mul_nonneg ha0 hI) (mul_nonneg (by positivity) (sub_nonneg.2 w1))
    linarith only [h6]
  · rw [indicator_of_notMem hθ, add_zero]
    rcases le_or_gt (dbl θ ^ 2) (1 / 4) with h2 | h2
    · have h3 := mul_le_mul ha1 (radMoment_mono (q := q) hG h2 (by norm_num) (2 * m + 3)) hI (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ q / 200)
      have h5 : 0 ≤ ang i j θ * (q / 2 * dbl θ ^ 2 * radMoment G q (2 * m + 3) (dbl θ ^ 2)) := by positivity
      linarith only [h4, h5]
    · have h3 : 0 ≤ ang i j θ * ((q / 2 * dbl θ ^ 2 - q / 200) * radMoment G q (2 * m + 3) (dbl θ ^ 2)) :=
        mul_nonneg ha0 (mul_nonneg (by nlinarith only [h2, hq]) hI)
      have h4 : 0 ≤ 2 ^ (i + j) * radMoment G q (2 * m + 3) (1 / 4) * (q / 200) := by positivity
      linarith only [h3, h4]

private theorem integral_angle_nonneg (hG : 0 < G) (hq : 0 < q) {m i j : ℕ} (hij : i + j = m + 1)
    (hi : IntegrableOn (fun θ => ang i j θ * excess G q m (dbl θ ^ 2)) (Ioo (-Real.pi) Real.pi)) :
    0 ≤ ∫ θ in Ioo (-Real.pi) Real.pi, ang i j θ * excess G q m (dbl θ ^ 2) := by
  rcases le_or_gt (q ^ 2 * G / 80) ((m : ℝ) + 1) with h | h
  · exact integral_nonneg fun θ => mul_nonneg (ang_nonneg i j θ) (excess_large hG hq h θ)
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have hw : window ⊆ Ioo (-Real.pi) Real.pi := fun θ hθ => ⟨by linarith only [hθ.1, hπ], by linarith only [hθ.2, hπ]⟩
  have hwm : MeasurableSet window := measurableSet_Icc
  have hfin : volume (Ioo (-Real.pi) Real.pi) ≠ ⊤ := by simp
  have i1 : IntegrableOn (fun _ : ℝ => -(q / 200)) (Ioo (-Real.pi) Real.pi) := integrableOn_const hfin
  have i2 : IntegrableOn (window.indicator fun _ : ℝ => 3 * q / 8) (Ioo (-Real.pi) Real.pi) := (integrableOn_const (C := 3 * q / 8) hfin).indicator hwm
  have h1 := setIntegral_mono_on ((i1.add i2).const_mul (2 ^ (i + j) * radMoment G q (2 * m + 3) (1 / 4))) hi measurableSet_Ioo
    fun θ _ => excess_small hG hq hij h.le θ
  refine le_trans ?_ h1
  have h2 := integral_add i1 i2
  simp only [Pi.add_apply]
  rw [integral_const_mul, h2, setIntegral_indicator hwm, inter_eq_right.2 hw, setIntegral_const, setIntegral_const, window, Real.volume_real_Icc_of_le (by linarith only []),
    Real.volume_real_Ioo_of_le (by linarith only [hπ]), smul_eq_mul, smul_eq_mul]
  have h0 := radMoment_nonneg G q (2 * m + 3) (1 / 4)
  refine mul_nonneg (by positivity) ?_
  nlinarith only [hq, hπ']

/-! ### Polar coordinates -/

private theorem polar_eq (G q : ℝ) (i j : ℕ) (r θ : ℝ) :
    r * ((r * Real.cos θ + r * Real.sin θ) ^ (2 * (i + 1)) * (r * Real.cos θ - r * Real.sin θ) ^ (2 * (j + 1)) * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 - 201 / 200 * q) *
      Real.exp (G * q / 2 * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) - G / 4 * ((r * Real.cos θ) ^ 4 + (r * Real.sin θ) ^ 4))) =
    ang (i + 1) (j + 1) θ * (r ^ (2 * (i + j + 1) + 5) * radWeight G q (dbl θ ^ 2) r - 201 / 200 * q * (r ^ (2 * (i + j + 1) + 3) * radWeight G q (dbl θ ^ 2) r)) := by
  have h := Real.sin_sq_add_cos_sq θ
  have e1 : (r * Real.cos θ + r * Real.sin θ) ^ 2 = r ^ 2 * (1 + dbl θ) := by
    rw [dbl]
    linear_combination r ^ 2 * h
  have e2 : (r * Real.cos θ - r * Real.sin θ) ^ 2 = r ^ 2 * (1 - dbl θ) := by
    rw [dbl]
    linear_combination r ^ 2 * h
  have e3 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * h
  have e4 : (r * Real.cos θ) ^ 4 + (r * Real.sin θ) ^ 4 = (1 - dbl θ ^ 2 / 2) * r ^ 4 := by
    rw [dbl]
    linear_combination r ^ 4 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) * h
  rw [pow_mul, pow_mul, e1, e2, e3, e4, ang, radWeight, mul_assoc (G / 4), mul_pow, mul_pow]
  ring

private theorem integrable_polar (hG : 0 < G) (q : ℝ) (i j m : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => ang i j p.1 * (p.2 ^ (2 * m + 5) * radWeight G q (dbl p.1 ^ 2) p.2 - 201 / 200 * q * (p.2 ^ (2 * m + 3) * radWeight G q (dbl p.1 ^ 2) p.2)))
      (Ioo (-Real.pi) Real.pi ×ˢ Ioi 0) (volume.prod volume) := by
  have hc := continuous_ang i j
  have hd := continuous_dbl
  set K := Real.exp ((G * q / 2 + 1) ^ 2 * (2 / G)) with hK
  have hgauss (k : ℕ) : IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-1 * r ^ 2)) (Ioi 0) := integrableOn_gauss k
  have h1 : Integrable (fun p : ℝ × ℝ => (2 ^ (i + j) : ℝ) * (K * (p.2 ^ (2 * m + 5) * Real.exp (-1 * p.2 ^ 2) + 201 / 200 * |q| * (p.2 ^ (2 * m + 3) * Real.exp (-1 * p.2 ^ 2)))))
      ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod (volume.restrict (Ioi 0))) :=
    (integrable_const (2 ^ (i + j) : ℝ)).mul_prod (((hgauss (2 * m + 5)).add ((hgauss (2 * m + 3)).const_mul (201 / 200 * |q|))).const_mul K)
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine h1.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    unfold radWeight
    fun_prop
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
    have hr (k : ℕ) : 0 ≤ p.2 ^ k := pow_nonneg (le_of_lt hp.2) k
    have hw0 := (radWeight_pos G q (dbl p.1 ^ 2) p.2).le
    have hw := radWeight_le (q := q) hG (dbl_sq_le p.1) p.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ang_nonneg i j p.1)]
    refine mul_le_mul (ang_le i j p.1) ?_ (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (201 / 200 * q), abs_mul (201 / 200), abs_of_nonneg (mul_nonneg (hr _) hw0), abs_of_nonneg (mul_nonneg (hr _) hw0), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 201 / 200)]
    have a1 := mul_le_mul_of_nonneg_left hw (hr (2 * m + 5))
    have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (hr (2 * m + 3))) (by positivity : 0 ≤ 201 / 200 * |q|)
    linarith only [a1, a2]

/-- **The inequality for one site** (e.magn.site): for all even powers `≥ 2` the mean of `x² + y²` is at least `(1 + 1/200) q`. -/
theorem oneSite_nonneg (hG : 0 < G) (hq : 0 < q) (i j : ℕ) :
    0 ≤ ∫ z : ℝ × ℝ, (z.1 + z.2) ^ (2 * (i + 1)) * (z.1 - z.2) ^ (2 * (j + 1)) * (z.1 ^ 2 + z.2 ^ 2 - 201 / 200 * q) *
      Real.exp (G * q / 2 * (z.1 ^ 2 + z.2 ^ 2) - G / 4 * (z.1 ^ 4 + z.2 ^ 4)) := by
  have hi := integrable_polar hG q (i + 1) (j + 1) (i + j + 1)
  have e := setIntegral_prod _ hi
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, smul_eq_mul, polar_eq]
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [e]
  have h (θ : ℝ) : ∫ r in Ioi (0 : ℝ), ang (i + 1) (j + 1) θ * (r ^ (2 * (i + j + 1) + 5) * radWeight G q (dbl θ ^ 2) r -
      201 / 200 * q * (r ^ (2 * (i + j + 1) + 3) * radWeight G q (dbl θ ^ 2) r)) = ang (i + 1) (j + 1) θ * excess G q (i + j + 1) (dbl θ ^ 2) := by
    rw [integral_const_mul, integral_sub (integrableOn_radMoment hG (dbl_sq_le θ) _) ((integrableOn_radMoment hG (dbl_sq_le θ) _).const_mul _), integral_const_mul]
    rfl
  have hi2 : IntegrableOn (fun θ => ∫ r in Ioi (0 : ℝ), ang (i + 1) (j + 1) θ * (r ^ (2 * (i + j + 1) + 5) * radWeight G q (dbl θ ^ 2) r -
      201 / 200 * q * (r ^ (2 * (i + j + 1) + 3) * radWeight G q (dbl θ ^ 2) r))) (Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  simp only [h] at hi2 ⊢
  exact integral_angle_nonneg hG hq (by omega) hi2

end Phi44Eps.Proofs.MassDerivative
