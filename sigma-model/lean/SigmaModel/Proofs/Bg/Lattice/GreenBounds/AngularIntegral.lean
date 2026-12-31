module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A one-coordinate formula for the plane Green increment

An angular slice gives an alternative to the Gaussian multiplier in L2593.
The angular integral is adapted from the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Walk/GreenSlice.lean`.

-/

public section

open MeasureTheory Set Real

namespace SigmaModel.Bg.GreenBounds

private theorem angularCosIntegral (c : ℝ) (n : ℤ) :
    (∫ t in Ico (-π) π, cos (c + (n : ℝ) * t)) =
      if n = 0 then 2 * π * cos c else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [measureReal_def, Real.volume_Ico, Real.pi_pos.le, two_mul]
  · have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [ite_eq_right hn, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => sin (c + (n : ℝ) * t) / n)
        (cos (c + (n : ℝ) * t)) t := by
      simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hn'] using
        (((hasDerivAt_id t).const_mul (n : ℝ)).const_add c).sin.div_const (n : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [sin_add, mul_neg, sin_int_mul_pi, cos_neg]

private theorem angularStencil (a c : ℝ) (ha : 0 < a) :
    let u (n : ℤ) := ∫ t in Ico (-π) π, cos (c + (n : ℝ) * t) / (a + 2 - 2 * cos t)
    ∀ n : ℤ, (a + 2) * u n - u (n + 1) - u (n - 1) =
      if n = 0 then 2 * π * cos c else 0 := by
  dsimp only
  intro n
  let f (z : ℤ) (t : ℝ) := cos (c + (z : ℝ) * t) / (a + 2 - 2 * cos t)
  have hd (t : ℝ) : 0 < a + 2 - 2 * cos t := by linarith [cos_le_one t]
  have hi (z : ℤ) : IntegrableOn (f z) (Ico (-π) π) := by
    have hc : Continuous (f z) := Continuous.div (by fun_prop)
      (by fun_prop) fun t => (hd t).ne'
    exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  change (a + 2) * (∫ t in Ico (-π) π, f n t) - (∫ t in Ico (-π) π, f (n + 1) t) -
    (∫ t in Ico (-π) π, f (n - 1) t) = _
  have hm : IntegrableOn (fun t => (a + 2) * f n t - f (n + 1) t) (Ico (-π) π) :=
    ((hi n).const_mul _).sub (hi _)
  rw [← integral_const_mul, ← integral_sub ((hi n).const_mul _) (hi (n + 1)),
    ← integral_sub hm (hi (n - 1)), ← angularCosIntegral c n]
  apply integral_congr_ae
  filter_upwards with t
  change (a + 2) * f n t - f (n + 1) t - f (n - 1) t = _
  have hs : c + ((n + 1 : ℤ) : ℝ) * t = (c + (n : ℝ) * t) + t := by push_cast; ring
  have ht : c + ((n - 1 : ℤ) : ℝ) * t = (c + (n : ℝ) * t) - t := by push_cast; ring
  dsimp only [f]
  rw [hs, ht, cos_add (c + (n : ℝ) * t) t, cos_sub]
  field_simp [(hd t).ne']
  ring

private theorem expAbsStencil (k : ℝ) (n : ℤ) :
    2 * cosh k * exp (-k * |(n : ℝ)|) -
      exp (-k * |((n + 1 : ℤ) : ℝ)|) - exp (-k * |((n - 1 : ℤ) : ℝ)|) =
      if n = 0 then 2 * sinh k else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_right hn.ne]
    have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn.le
    have hp : ((n + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show n + 1 ≤ 0 by omega)
    have hm : ((n - 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show n - 1 ≤ 0 by omega)
    rw [abs_of_nonpos hn', abs_of_nonpos hp, abs_of_nonpos hm, Int.cast_add, Int.cast_sub,
      Int.cast_one, cosh_eq]
    ring_nf
    simp only [exp_add, exp_neg]
    ring
  · simp [cosh_eq, sinh_eq]
    ring
  · rw [ite_eq_right hn.ne']
    have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn.le
    have hp : 0 ≤ ((n + 1 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ n + 1 by omega)
    have hm : 0 ≤ ((n - 1 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ n - 1 by omega)
    rw [abs_of_nonneg hn', abs_of_nonneg hp, abs_of_nonneg hm, Int.cast_add, Int.cast_sub,
      Int.cast_one, cosh_eq]
    ring_nf
    simp only [exp_sub, exp_neg]
    ring

private theorem eq_zero_of_bounded_angularStencil {a : ℝ} (ha : 0 < a)
    (w : ℤ → ℝ) (hb : BddAbove (range fun n => |w n|))
    (hw : ∀ n : ℤ, (a + 2) * w n = w (n + 1) + w (n - 1)) :
    ∀ n, w n = 0 := by
  let B := sSup (range fun n => |w n|)
  have hB (n : ℤ) : |w n| ≤ B := le_csSup hb ⟨n, rfl⟩
  have hpos : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hlt : (a + 2) * B ≤ 2 * B := by
    rw [← le_div_iff₀' (by linarith : 0 < a + 2)]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨n, rfl⟩
    rw [le_div_iff₀' (by linarith : 0 < a + 2), ← abs_of_pos (by linarith : 0 < a + 2),
      ← abs_mul, hw]
    exact (abs_add_le ..).trans (by linarith only [hB (n + 1), hB (n - 1)])
  have hz : B = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith only [hlt]) ha) hpos
  exact fun n => abs_eq_zero.mp (le_antisymm ((hB n).trans_eq hz) (abs_nonneg _))

/-- The angular transform in one coordinate, with the factor 2π for unnormalized measure. -/
theorem greenAngularIntegral {a : ℝ} (ha : 0 < a) (c : ℝ) (n : ℤ) :
    (∫ t in Ico (-π) π, cos (c + (n : ℝ) * t) / (a + 2 - 2 * cos t)) =
      2 * π * cos c *
        (exp (-(2 * arsinh (√a / 2)) * |(n : ℝ)|) / (2 * √a * √(1 + a / 4))) := by
  let k := 2 * arsinh (√a / 2)
  have hk : 0 < k := mul_pos (by norm_num) (arsinh_pos_iff.mpr (by positivity))
  have hs : 2 * sinh k = 2 * √a * √(1 + a / 4) := by
    change 2 * sinh (2 * arsinh (√a / 2)) = _
    rw [sinh_two_mul, sinh_arsinh, cosh_arsinh, div_pow, sq_sqrt ha.le]
    norm_num
    ring
  have hcosh : 2 * cosh k = a + 2 := by
    change 2 * cosh (2 * arsinh (√a / 2)) = _
    rw [cosh_two_mul, cosh_arsinh, sinh_arsinh, sq_sqrt (by positivity), div_pow, sq_sqrt ha.le]
    ring
  let M := (2 * π * cos c) / (2 * sinh k)
  let u (n : ℤ) := ∫ t in Ico (-π) π, cos (c + (n : ℝ) * t) / (a + 2 - 2 * cos t)
  let v (n : ℤ) := M * exp (-k * |(n : ℝ)|)
  have hst (z : ℤ) : (a + 2) * v z - v (z + 1) - v (z - 1) =
      if z = 0 then 2 * π * cos c else 0 := by
    change (a + 2) * (M * _) - M * _ - M * _ = _
    rw [← hcosh]
    calc
      _ = M * (2 * cosh k * exp (-k * |(z : ℝ)|) -
          exp (-k * |((z + 1 : ℤ) : ℝ)|) - exp (-k * |((z - 1 : ℤ) : ℝ)|)) := by ring
      _ = _ := by
        rw [expAbsStencil]
        split_ifs
        · exact div_mul_cancel₀ _ (by rw [hs]; positivity)
        · ring
  have hb (z : ℤ) : |u z - v z| ≤ (1 / a) * (2 * π) + |M| := by
    apply (abs_sub_le (u z) 0 (v z)).trans
    rw [sub_zero, zero_sub, abs_neg]
    refine add_le_add ?_ ?_
    · change ‖u z‖ ≤ _
      unfold u
      apply (norm_integral_le_of_norm_le_const (C := 1 / a) ?_).trans
      · simp [measureReal_def, Real.volume_Ico, Real.pi_pos.le, two_mul]
      · filter_upwards with t
        have h : a ≤ a + 2 - 2 * cos t := by linarith [cos_le_one t]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (ha.trans_le h),
          div_le_div_iff₀ (ha.trans_le h) ha,
          one_mul]
        exact (mul_le_of_le_one_left ha.le (abs_cos_le_one _)).trans h
    · rw [show v z = M * exp (-k * |(z : ℝ)|) from rfl, abs_mul,
        abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (abs_nonneg _)))
  have he := eq_zero_of_bounded_angularStencil ha (fun z => u z - v z)
    ⟨_, by rintro _ ⟨z, rfl⟩; exact hb z⟩ (fun z => by
      have hu := angularStencil a c ha z
      change (a + 2) * u z - u (z + 1) - u (z - 1) = _ at hu
      linarith only [hu, hst z]) n
  change u n = _
  rw [show u n = v n from sub_eq_zero.mp he]
  change ((2 * π * cos c) / (2 * sinh k)) * _ = _
  rw [hs]
  ring

end SigmaModel.Bg.GreenBounds
