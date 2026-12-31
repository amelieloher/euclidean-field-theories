module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Truncation of two tests with normalized fourth moments
General lemmas for `CalPosteriorCovariance`, P2:L4707: cutting two tests with fourth norms at most
one at the height `T` changes their covariance by at most `4 / T`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

/-- A norm bound in `L⁴` is a bound for the integral of the fourth power. -/
theorem integral_pow_four_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : MemLp f 4 μ) (h : (eLpNorm f 4 μ).toReal ≤ 1) :
    Integrable (fun x => f x ^ 4) μ ∧ ∫ x, f x ^ 4 ∂μ ≤ 1 := by
  have e : ∀ x, ‖f x‖ ^ (4 : ℝ≥0∞).toReal = f x ^ 4 := fun x => by
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by simp, Real.rpow_natCast, Real.norm_eq_abs,
      Even.pow_abs (by decide)]
  have hi := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [e] at hi
  refine ⟨hi, ?_⟩
  have h0 : (0 : ℝ) ≤ ∫ x, f x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)] at h
  simp only [e] at h
  by_contra hc
  exact absurd h (not_le.mpr (Real.one_lt_rpow (not_le.mp hc) (by norm_num)))

private theorem abs_sub_clamp_le {x T : ℝ} (hT : 0 < T) :
    |x - max (-T) (min x T)| ≤ x ^ 2 / T := by
  have key : T * |x - max (-T) (min x T)| ≤ x ^ 2 := by
    rcases le_total x T with h1 | h1
    · rcases le_total (-T) x with h2 | h2
      · rw [min_eq_left h1, max_eq_right h2, sub_self, abs_zero, mul_zero]
        positivity
      · rw [min_eq_left h1, max_eq_left h2, abs_of_nonpos (by linarith)]
        nlinarith
    · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      nlinarith
  rw [le_div_iff₀ hT, mul_comm]
  exact key

private theorem abs_clamp_le {x T : ℝ} (hT : 0 < T) : |max (-T) (min x T)| ≤ |x| := by
  have := le_abs_self x
  have := neg_abs_le x
  have := abs_nonneg x
  rcases le_total x T with h1 | h1
  · rcases le_total (-T) x with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
    · rw [min_eq_left h1, max_eq_left h2, abs_neg, abs_of_pos hT]
      linarith
  · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_pos hT]
    linarith

/-- The covariance of two tests with fourth norms at most one is that of their truncations at
height `T`, up to `4 / T`. -/
theorem abs_cov_sub_cov_clamp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hXm : Measurable X) (hYm : Measurable Y)
    (hX : Integrable (fun x => X x ^ 4) μ) (hX1 : ∫ x, X x ^ 4 ∂μ ≤ 1)
    (hY : Integrable (fun x => Y x ^ 4) μ) (hY1 : ∫ x, Y x ^ 4 ∂μ ≤ 1) {T : ℝ} (hT : 0 < T) :
    |((∫ x, X x * Y x ∂μ) - (∫ x, X x ∂μ) * ∫ x, Y x ∂μ) -
      ((∫ x, max (-T) (min (X x) T) * max (-T) (min (Y x) T) ∂μ) -
        (∫ x, max (-T) (min (X x) T) ∂μ) * ∫ x, max (-T) (min (Y x) T) ∂μ)| ≤ 4 / T := by
  set X' := fun x => max (-T) (min (X x) T) with hX'
  set Y' := fun x => max (-T) (min (Y x) T) with hY'
  have hX'm : Measurable X' := measurable_const.max (hXm.min measurable_const)
  have hY'm : Measurable Y' := measurable_const.max (hYm.min measurable_const)
  have sq : ∀ {Z : Ω → ℝ}, Measurable Z → Integrable (fun x => Z x ^ 4) μ →
      ∫ x, Z x ^ 4 ∂μ ≤ 1 → Integrable (fun x => Z x ^ 2) μ ∧ ∫ x, Z x ^ 2 ∂μ ≤ 1 ∧
        Integrable Z μ ∧ ∫ x, |Z x| ∂μ ≤ 1 := by
    intro Z hZm h4 h1
    have hb : Integrable (fun x => (1 + Z x ^ 4) / 2) μ := ((integrable_const 1).add h4).div_const 2
    have p2 : ∀ x, Z x ^ 2 ≤ (1 + Z x ^ 4) / 2 := fun x => by
      nlinarith [sq_nonneg (Z x ^ 2 - 1)]
    have h2 : Integrable (fun x => Z x ^ 2) μ := by
      refine hb.mono' (hZm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact p2 x
    have h21 : ∫ x, Z x ^ 2 ∂μ ≤ 1 := by
      refine (integral_mono h2 hb p2).trans ?_
      rw [integral_div, integral_add (integrable_const 1) h4]
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    have hb' : Integrable (fun x => (1 + Z x ^ 2) / 2) μ :=
      ((integrable_const 1).add h2).div_const 2
    have p1 : ∀ x, |Z x| ≤ (1 + Z x ^ 2) / 2 := fun x => by
      nlinarith [sq_nonneg (|Z x| - 1), sq_abs (Z x)]
    have hi : Integrable Z μ := by
      refine hb'.mono' hZm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]
      exact p1 x
    refine ⟨h2, h21, hi, (integral_mono hi.abs hb' p1).trans ?_⟩
    rw [integral_div, integral_add (integrable_const 1) h2]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  obtain ⟨hX2, hX21, hXi, hXa⟩ := sq hXm hX hX1
  obtain ⟨hY2, hY21, hYi, hYa⟩ := sq hYm hY hY1
  have hX'i : Integrable X' μ := hXi.mono hX'm.aestronglyMeasurable
    (ae_of_all _ fun x => abs_clamp_le hT)
  have hY'i : Integrable Y' μ := hYi.mono hY'm.aestronglyMeasurable
    (ae_of_all _ fun x => abs_clamp_le hT)
  let G := fun x => (((X x ^ 4 + Y x ^ 2) / 2) + ((X x ^ 2 + Y x ^ 4) / 2)) / T
  have hG : Integrable G μ :=
    (((hX.add hY2).div_const 2).add ((hX2.add hY).div_const 2)).div_const T
  have hG1 : ∫ x, G x ∂μ ≤ 2 / T := by
    simp only [G]
    have i1 : Integrable (fun x => (X x ^ 4 + Y x ^ 2) / 2) μ := (hX.add hY2).div_const 2
    have i2 : Integrable (fun x => (X x ^ 2 + Y x ^ 4) / 2) μ := (hX2.add hY).div_const 2
    rw [integral_div, integral_add i1 i2, integral_div, integral_div, integral_add hX hY2,
      integral_add hX2 hY]
    exact div_le_div_of_nonneg_right (by linarith) hT.le
  have hXY : Integrable (fun x => X x * Y x) μ := by
    refine (((hX2.add hY2).div_const 2)).mono' (hXm.mul hYm).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change _ ≤ (X x ^ 2 + Y x ^ 2) / 2
    nlinarith [sq_nonneg (|X x| - |Y x|), sq_abs (X x), sq_abs (Y x)]
  have hXY' : Integrable (fun x => X' x * Y' x) μ := by
    refine hXY.norm.mono' (hX'm.mul hY'm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul (abs_clamp_le hT) (abs_clamp_le hT) (norm_nonneg _) (norm_nonneg _)
  have h1 : |(∫ x, X x * Y x ∂μ) - ∫ x, X' x * Y' x ∂μ| ≤ 2 / T := by
    rw [← integral_sub hXY hXY', ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hG (ae_of_all _ fun x => ?_)).trans hG1
    have a : |X x - X' x| ≤ X x ^ 2 / T := abs_sub_clamp_le hT
    have b : |Y x - Y' x| ≤ Y x ^ 2 / T := abs_sub_clamp_le hT
    have c : |X' x| ≤ |X x| := abs_clamp_le hT
    have e : X x * Y x - X' x * Y' x = (X x - X' x) * Y x + X' x * (Y x - Y' x) := by ring
    have m1 : X x ^ 2 * |Y x| ≤ (X x ^ 4 + Y x ^ 2) / 2 := by
      nlinarith [sq_nonneg (X x ^ 2 - |Y x|), sq_abs (Y x)]
    have m2 : |X x| * Y x ^ 2 ≤ (X x ^ 2 + Y x ^ 4) / 2 := by
      nlinarith [sq_nonneg (Y x ^ 2 - |X x|), sq_abs (X x)]
    rw [Real.norm_eq_abs, e]
    calc |(X x - X' x) * Y x + X' x * (Y x - Y' x)|
        ≤ |X x - X' x| * |Y x| + |X' x| * |Y x - Y' x| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ X x ^ 2 / T * |Y x| + |X x| * (Y x ^ 2 / T) :=
          add_le_add (mul_le_mul_of_nonneg_right a (abs_nonneg _))
            (mul_le_mul c b (abs_nonneg _) (abs_nonneg _))
      _ = (X x ^ 2 * |Y x| + |X x| * Y x ^ 2) / T := by ring
      _ ≤ G x := div_le_div_of_nonneg_right (add_le_add m1 m2) hT.le
  have diff : ∀ {Z Z' : Ω → ℝ}, Integrable Z μ → Integrable Z' μ → Integrable (fun x => Z x ^ 2) μ →
      ∫ x, Z x ^ 2 ∂μ ≤ 1 → (∀ x, |Z x - Z' x| ≤ Z x ^ 2 / T) →
      |(∫ x, Z x ∂μ) - ∫ x, Z' x ∂μ| ≤ 1 / T := by
    intro Z Z' hZ hZ' h2 h21 h
    rw [← integral_sub hZ hZ', ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (h2.div_const T) (ae_of_all _ h)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right h21 hT.le
  have dX := diff hXi hX'i hX2 hX21 fun x => abs_sub_clamp_le hT
  have dY := diff hYi hY'i hY2 hY21 fun x => abs_sub_clamp_le hT
  have bY : |∫ x, Y x ∂μ| ≤ 1 := (abs_integral_le_integral_abs).trans hYa
  have bX' : |∫ x, X' x ∂μ| ≤ 1 :=
    (abs_integral_le_integral_abs).trans
      ((integral_mono hX'i.abs hXi.abs fun x => abs_clamp_le hT).trans hXa)
  have h2 : |(∫ x, X x ∂μ) * (∫ x, Y x ∂μ) - (∫ x, X' x ∂μ) * ∫ x, Y' x ∂μ| ≤ 2 / T := by
    have e : (∫ x, X x ∂μ) * (∫ x, Y x ∂μ) - (∫ x, X' x ∂μ) * (∫ x, Y' x ∂μ) =
        ((∫ x, X x ∂μ) - ∫ x, X' x ∂μ) * (∫ x, Y x ∂μ) +
          (∫ x, X' x ∂μ) * ((∫ x, Y x ∂μ) - ∫ x, Y' x ∂μ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, show (2 : ℝ) / T = 1 / T * 1 + 1 * (1 / T) by ring]
    exact add_le_add (mul_le_mul dX bY (abs_nonneg _) (by positivity))
      (mul_le_mul bX' dY (abs_nonneg _) zero_le_one)
  rw [abs_le] at h1 h2 ⊢
  have e : (4 : ℝ) / T = 2 / T + 2 / T := by ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end SigmaModel
