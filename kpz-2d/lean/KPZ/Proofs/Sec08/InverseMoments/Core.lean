module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import KPZ.Proofs.Sec08.InverseMoments.Domination
import Mathlib.Analysis.Convex.Slope

/-!
# The convexity argument of Step 1 of the proof of Lemma 8.4

Let `V` have distribution function `Φ ∘ g` with `g` concave, with
`g(-log 2) ≤ b` and `g(4b²+2) ≥ 2b` (the secant of `h = g⁻¹` on `[b, 2b]` has slope at most
`Cb`). Convexity to the left gives `g(y) ≤ b - σ(y₁ - y)` for `y < y₁ = -log 2`, with
`σ = b / (y₂ - y₁)`, so `V` dominates `y₁ - (b - Z)₊/σ` for `Z` standard normal, and the Gaussian
exponential moment bounds `E e^{-pV}` (`h(Z) ≥ -log 2 - Cb(b + |Z|)` of the paper).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.InverseMoments

private theorem lintegral_gauss_exp (q : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-q * z)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.exp (q ^ 2 / 2)) := by
  have hint := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-q)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  congr 1
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (-q)
  rw [mgf] at h
  simp only [zero_mul, zero_add] at h
  rw [h]
  congr 1
  simp only [NNReal.coe_one]
  ring

/-- The Gaussian comparison variable `y₁ - (b - z)₊ / σ`. -/
private theorem lintegral_comparison (p σ y₁ b : ℝ) (hp : 0 < p) (hσ : 0 < σ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-p * (y₁ - max (b - z) 0 / σ))) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.exp (-p * y₁)) *
        (1 + ENNReal.ofReal (Real.exp (p / σ * b + (p / σ) ^ 2 / 2))) := by
  have hpt : ∀ z : ℝ, ENNReal.ofReal (Real.exp (-p * (y₁ - max (b - z) 0 / σ))) ≤
      ENNReal.ofReal (Real.exp (-p * y₁)) *
        (1 + ENNReal.ofReal (Real.exp (p / σ * b)) * ENNReal.ofReal (Real.exp (-(p / σ) * z))) := by
    intro z
    have h : Real.exp (-p * (y₁ - max (b - z) 0 / σ)) =
        Real.exp (-p * y₁) * Real.exp (p / σ * max (b - z) 0) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [h, ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (b - z) 0 with hz | hz
    · rw [max_eq_right hz]; simp
      exact (Real.exp_pos _).le
    · rw [max_eq_left hz]
      have : p / σ * (b - z) = p / σ * b + -(p / σ) * z := by ring
      rw [this]
      linarith
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-p * y₁)) *
        (1 + ENNReal.ofReal (Real.exp (p / σ * b)) *
          ENNReal.ofReal (Real.exp (-(p / σ) * z))) ∂gaussianReal 0 1 := lintegral_mono hpt
    _ = _ := by
      have hm : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-(p / σ) * z)) := by fun_prop
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left measurable_const, lintegral_const_mul _ hm, lintegral_gauss_exp]
      simp [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- Convexity to the left of `y₁ = -log 2`: `g(y) ≤ b - σ(y₁ - y)` with `σ = b/(y₂ - y₁)`. -/
private theorem concave_left {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g) {b y₁ y₂ y : ℝ}
    (hy : y < y₁) (hy₁ : y₁ < y₂) (h1 : g y₁ ≤ b) (h2 : 2 * b ≤ g y₂) :
    g y ≤ b - b / (y₂ - y₁) * (y₁ - y) := by
  have hs := hg.slope_anti_adjacent (mem_univ y) (mem_univ y₂) hy hy₁
  have hD : 0 < y₂ - y₁ := sub_pos.2 hy₁
  have hE : 0 < y₁ - y := sub_pos.2 hy
  have h3 : b / (y₂ - y₁) ≤ (g y₂ - g y₁) / (y₂ - y₁) :=
    div_le_div_of_nonneg_right (by linarith) hD.le
  have h4 := h3.trans hs
  rw [le_div_iff₀ hE] at h4
  linarith

theorem exp_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {V : Ω → ℝ} (hV : AEMeasurable V P) {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g)
    (hcdf : ∀ z, (P {ω | V ω ≤ z}).toReal = cdf (gaussianReal 0 1) (g z))
    {b : ℝ} (hb : 1 ≤ b) (h1 : g (-Real.log 2) ≤ b) (h2 : 2 * b ≤ g (4 * b ^ 2 + 2))
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * V ω)) ∂P ≤
      ENNReal.ofReal (2 ^ (p + 1) * Real.exp ((7 * p + 25 * p ^ 2) * b ^ 2)) := by
  set y₁ : ℝ := -Real.log 2 with hy₁
  set y₂ : ℝ := 4 * b ^ 2 + 2 with hy₂
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := 2) two_pos (by norm_num); linarith
  have hlog0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb0 : 0 < b := by linarith
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  have hD : 0 < y₂ - y₁ := by rw [hy₂, hy₁]; nlinarith
  have hD7 : y₂ - y₁ ≤ 7 * b ^ 2 := by rw [hy₂, hy₁]; nlinarith
  set σ : ℝ := b / (y₂ - y₁) with hσ
  have hσ0 : 0 < σ := div_pos hb0 hD
  -- the comparison variable
  have hdom : ∀ y, P {ω | V ω ≤ y} ≤
      (gaussianReal 0 1) {z | y₁ - max (b - z) 0 / σ ≤ y} := by
    intro y
    rcases le_or_gt y₁ y with hy | hy
    · have : {z : ℝ | y₁ - max (b - z) 0 / σ ≤ y} = univ := by
        refine eq_univ_of_forall fun z => ?_
        have : 0 ≤ max (b - z) 0 / σ := div_nonneg (le_max_right _ _) hσ0.le
        simp only [mem_ofPred_eq]; linarith
      rw [this, measure_univ]; exact prob_le_one
    · have hset : {z : ℝ | y₁ - max (b - z) 0 / σ ≤ y} = Iic (b - σ * (y₁ - y)) := by
        ext z
        simp only [mem_ofPred_eq, mem_Iic]
        have hpos : 0 < σ * (y₁ - y) := mul_pos hσ0 (sub_pos.2 hy)
        have e : y₁ - max (b - z) 0 / σ ≤ y ↔ y₁ - y ≤ max (b - z) 0 / σ := by
          constructor <;> intro h <;> linarith
        rw [e, le_div_iff₀ hσ0, le_max_iff]
        constructor
        · rintro (h | h)
          · nlinarith
          · nlinarith
        · intro h; left; nlinarith
      rw [hset]
      have hg' := concave_left hg hy (by rw [hy₁, hy₂]; nlinarith) h1 h2
      have hle : g y ≤ b - σ * (y₁ - y) := hg'
      have e1 : P {ω | V ω ≤ y} = ENNReal.ofReal (cdf (gaussianReal 0 1) (g y)) := by
        rw [← hcdf, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have e2 : gaussianReal 0 1 (Iic (b - σ * (y₁ - y))) =
          ENNReal.ofReal (cdf (gaussianReal 0 1) (b - σ * (y₁ - y))) := by
        rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [e1, e2]
      exact ENNReal.ofReal_le_ofReal (monotone_cdf _ hle)
  have hY : Measurable fun z : ℝ => y₁ - max (b - z) 0 / σ := by fun_prop
  have hq0 : 0 < p / σ := div_pos hp hσ0
  have hq7 : p / σ ≤ 7 * p * b := by
    rw [hσ, div_div_eq_mul_div, div_le_iff₀ hb0]
    have : p * (y₂ - y₁) ≤ p * (7 * b ^ 2) := mul_le_mul_of_nonneg_left hD7 hp.le
    nlinarith
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * V ω)) ∂P
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-p * (y₁ - max (b - z) 0 / σ))) ∂gaussianReal 0 1 :=
        lintegral_exp_neg_le_of_cdf_le P (gaussianReal 0 1) hV hY.aemeasurable hp hdom
    _ ≤ _ := lintegral_comparison p σ y₁ b hp hσ0
    _ ≤ _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hE : p / σ * b + (p / σ) ^ 2 / 2 ≤ (7 * p + 25 * p ^ 2) * b ^ 2 := by
        have h7 : p / σ * b ≤ 7 * p * b * b := mul_le_mul_of_nonneg_right hq7 hb0.le
        have h8 : (p / σ) ^ 2 ≤ (7 * p * b) ^ 2 := pow_le_pow_left₀ hq0.le hq7 2
        nlinarith [sq_nonneg b, sq_nonneg p, mul_pos hp hp]
      have hc1 : 1 ≤ Real.exp (p / σ * b + (p / σ) ^ 2 / 2) :=
        Real.one_le_exp (by positivity)
      have hc2 := Real.exp_le_exp.2 hE
      have ha : Real.exp (-p * y₁) = 2 ^ p := by
        rw [Real.rpow_def_of_pos two_pos, hy₁]; congr 1; ring
      rw [ha, Real.rpow_add two_pos, Real.rpow_one]
      have : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos _
      nlinarith

end KPZ.InverseMoments
