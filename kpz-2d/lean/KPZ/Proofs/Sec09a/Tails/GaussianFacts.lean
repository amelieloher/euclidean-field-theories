module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import KPZ.Proofs.Foundations.Gaussian.GaussianTail
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Normal-distribution facts for Lemma 9.1

Facts about `Φ = cdf (gaussianReal 0 1)` used by `KPZ.normalScore_partA` and
`KPZ.normalScore_partB` (the proof of Lemma 9.1): `Φ(0) = 1/2`, `Φ(-u) = 1 - Φ(u)`, the bounds
`N̄(√Q) ≥ e^{-Q}` for `Q ≥ 4` (from the lower Mills bound of `KPZ.Foundations.gaussianTail`) and
`N̄(u) ≤ e^{-u²/2}` for `u ≥ 0`, and the secant inequality of a concave function.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZ.Tails

/-- Symmetry of the standard normal distribution function. -/
theorem stdNormal_cdf_neg (u : ℝ) :
    cdf (gaussianReal 0 1) (-u) = 1 - cdf (gaussianReal 0 1) u := by
  have h1 := KPZ.Ehrhard.EhrhardType.strictCDF_standardGaussian u
  have hm := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at hm
  rw [cdf_eq_real, ← h1]
  have h2 : (gaussianReal 0 1).real (Iic (-u)) = (gaussianReal 0 1).real (Ici u) := by
    rw [measureReal_def, measureReal_def]
    have := congrArg (fun ν : Measure ℝ => ν (Iic (-u))) hm
    simp only [Measure.map_apply measurable_neg measurableSet_Iic] at this
    rw [← this]
    congr 2
    ext t
    simp
  rw [h2, show Ici u = (Iio u)ᶜ from (compl_Iio).symm, probReal_compl_eq_one_sub measurableSet_Iio]
  rfl

theorem stdNormal_cdf_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have := stdNormal_cdf_neg 0
  rw [neg_zero] at this
  linarith

/-- `N̄(√Q) ≥ e^{-Q}` for `Q ≥ 4`, the proof of Lemma 9.1. -/
theorem exp_neg_le_tail_sqrt {Q : ℝ} (hQ : 4 ≤ Q) :
    Real.exp (-Q) ≤ 1 - cdf (gaussianReal 0 1) (Real.sqrt Q) := by
  set u := Real.sqrt Q with hu
  have hu2 : u ^ 2 = Q := Real.sq_sqrt (by linarith)
  have hu2' : 2 ≤ u := by
    rw [hu]
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt (by linarith)
  have hmills := (KPZ.Foundations.gaussianTail.1 u (by linarith)).1
  refine le_trans ?_ hmills
  have hpdf : gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
    rw [gaussianPDFReal_def]
    simp [mul_comm]
  have hsq : Real.sqrt (2 * Real.pi) < 2.51 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have hsqpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  -- polynomial bound `2.51 (1 + u²) ≤ u e^{u²/2}`
  have hexp : 2.51 * (1 + u ^ 2) ≤ u * Real.exp (u ^ 2 / 2) := by
    have hs : 0 ≤ u ^ 2 / 2 := by positivity
    have h := Real.sum_le_exp_of_nonneg hs 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    set s := u ^ 2 with hs'
    have hs4 : 4 ≤ s := by nlinarith
    have : 2.51 * (1 + s) ≤ u * (1 + s / 2 + (s / 2) ^ 2 / 2 + (s / 2) ^ 3 / 6 + (s / 2) ^ 4 / 24) := by
      have h1 : 2 * (1 + s / 2 + (s / 2) ^ 2 / 2 + (s / 2) ^ 3 / 6 + (s / 2) ^ 4 / 24) ≤
          u * (1 + s / 2 + (s / 2) ^ 2 / 2 + (s / 2) ^ 3 / 6 + (s / 2) ^ 4 / 24) :=
        mul_le_mul_of_nonneg_right hu2' (by positivity)
      nlinarith [h1, sq_nonneg s, mul_nonneg (sub_nonneg.2 hs4) (sub_nonneg.2 hs4),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hs4) (sub_nonneg.2 hs4)) (sub_nonneg.2 hs4),
        mul_nonneg (sub_nonneg.2 hs4) (by linarith : (0 : ℝ) ≤ s)]
    calc 2.51 * (1 + s) ≤ _ := this
      _ ≤ u * Real.exp (s / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
  -- assemble
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [hpdf]
  have : Real.exp (-Q) = Real.exp (-u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) := by
    rw [← Real.exp_add, ← hu2]; ring_nf
  rw [this]
  have hE := Real.exp_pos (-u ^ 2 / 2)
  have hE2 : Real.exp (-u ^ 2 / 2) * Real.exp (u ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -u ^ 2 / 2 + u ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have key : Real.exp (-u ^ 2 / 2) ≤ u / (1 + u ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h1 : u / (1 + u ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ = u / ((1 + u ^ 2) * Real.sqrt (2 * Real.pi)) := by
      field_simp
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : Real.sqrt (2 * Real.pi) * (1 + u ^ 2) ≤ u * Real.exp (u ^ 2 / 2) := by
      nlinarith [hsq, hexp, mul_pos hsqpos hpos]
    have h3 := mul_le_mul_of_nonneg_left h2 hE.le
    have h4 : Real.exp (-u ^ 2 / 2) * (u * Real.exp (u ^ 2 / 2)) = u := by
      rw [← mul_assoc, mul_comm _ u, mul_assoc, hE2, mul_one]
    nlinarith [h3, h4]
  calc Real.exp (-u ^ 2 / 2) * Real.exp (-u ^ 2 / 2)
      ≤ (u / (1 + u ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right key hE.le
    _ = u / (1 + u ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) := by ring

/-- `N̄(u) ≤ e^{-u²/2}` for `u ≥ 0`. -/
theorem tail_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 - cdf (gaussianReal 0 1) u ≤ Real.exp (-u ^ 2 / 2) := by
  have := (KPZ.Foundations.gaussianTail.2.1 u hu).1
  have h := Real.exp_pos (-u ^ 2 / 2)
  linarith

/-- Secant inequality of a concave function: for `x ≤ y ≤ z`,
`(y - x) g(z) ≤ (z - x) g(y) - (z - y) g(x)`. -/
theorem concave_secant {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g) {x y z : ℝ} (hxy : x ≤ y)
    (hyz : y ≤ z) : (y - x) * g z ≤ (z - x) * g y - (z - y) * g x := by
  rcases eq_or_lt_of_le (hxy.trans hyz) with h | h
  · have : y = x := le_antisymm (h ▸ hyz) hxy
    subst this
    have hz : z = y := by linarith
    subst hz
    simp
  · have hzx : 0 < z - x := by linarith
    have := hg.2 (mem_univ x) (mem_univ z) (div_nonneg (sub_nonneg.2 hyz) hzx.le)
      (div_nonneg (sub_nonneg.2 hxy) hzx.le) (by field_simp; ring)
    have hne : z - x ≠ 0 := hzx.ne'
    have hy : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [hy] at this
    simp only [smul_eq_mul] at this
    have h2 : (z - x) * (((z - y) / (z - x)) * g x + ((y - x) / (z - x)) * g z) ≤ (z - x) * g y :=
      mul_le_mul_of_nonneg_left this hzx.le
    have h3 : (z - x) * (((z - y) / (z - x)) * g x + ((y - x) / (z - x)) * g z) =
        (z - y) * g x + (y - x) * g z := by field_simp
    linarith

end KPZ.Tails
