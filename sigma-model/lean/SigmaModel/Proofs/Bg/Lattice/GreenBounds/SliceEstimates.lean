module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.PlaneSlice
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Error estimates for the angular slice

The expansion at L2593 can also be obtained from the angular transform.
The elementary estimates for the inverse hyperbolic sine, amplitude and
exponential follow the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Walk/GreenComparison.lean`.

-/

public section

open Set Real

namespace SigmaModel.Bg.GreenBounds

private theorem green_arsinh_upper {t : ℝ} (ht : 0 ≤ t) : arsinh t ≤ t := by
  have hm : Monotone (fun u : ℝ => u - arsinh u) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun u => (hasDerivAt_id u).sub (hasDerivAt_arsinh u)) fun u => ?_
    have h : 1 ≤ √(1 + u ^ 2) := one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  simpa only [arsinh_zero, sub_zero, sub_nonneg] using hm ht

private theorem green_arsinh_error {t : ℝ} (ht : 0 ≤ t) : t - arsinh t ≤ t ^ 3 := by
  have hm : Monotone (fun u : ℝ => arsinh u - u + u ^ 3) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun u => ((hasDerivAt_arsinh u).sub (hasDerivAt_id u)).add ((hasDerivAt_id u).pow 3))
      fun u => ?_
    have hb : 1 ≤ √(1 + u ^ 2) := one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    have hc : √(1 + u ^ 2) ≤ 1 + u ^ 2 := (sqrt_le_left (by positivity)).mpr (by
      nlinarith only [sq_nonneg u, sq_nonneg (u ^ 2)])
    have hd : 1 - u ^ 2 ≤ (√(1 + u ^ 2))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      nlinarith only [hc, mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hb)]
    change 0 ≤ (√(1 + u ^ 2))⁻¹ - 1 + 3 * u ^ 2 * 1
    nlinarith only [hd, sq_nonneg u]
  have h : 0 ≤ arsinh t - t + t ^ 3 := by simpa using hm ht
  linarith only [h]

private theorem green_arsinh_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4) :
    t / 5 ≤ arsinh t := by
  have hm : MonotoneOn (fun u : ℝ => arsinh u - u / 5) (Icc 0 4) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 4)
      (continuous_arsinh.sub (continuous_id.div_const 5)).continuousOn
      (fun u _ => ((hasDerivAt_arsinh u).sub ((hasDerivAt_id u).div_const 5)).hasDerivWithinAt)
      fun u hu => ?_
    have hu' := mem_Icc.mp (interior_subset hu)
    have hb : √(1 + u ^ 2) ≤ 5 :=
      (sqrt_le_left (by norm_num)).mpr
        (by nlinarith only [mul_nonneg hu'.1 (sub_nonneg.mpr hu'.2), hu'.2])
    apply sub_nonneg.mpr
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith only [hb]
  have h := hm (left_mem_Icc.mpr (by norm_num)) ht ht.1
  simpa only [arsinh_zero, zero_div, sub_zero, sub_nonneg] using h

private theorem green_slice_rate {r a : ℝ} (hr : 0 < r) (hr₈ : r ≤ 8)
    (hl : r ^ 2 / 4 ≤ a) (hu : a ≤ r ^ 2) (he : r ^ 2 - a ≤ r ^ 4) :
    r / 10 ≤ 2 * arsinh (√a / 2) ∧
      2 * arsinh (√a / 2) ≤ r ∧ r - 2 * arsinh (√a / 2) ≤ 2 * r ^ 3 := by
  have ha : 0 < a := (by positivity : 0 < r ^ 2 / 4).trans_le hl
  have hul : r / 2 ≤ √a := (le_sqrt (by positivity) ha.le).mpr (by linarith only [hl])
  have huu : √a ≤ r := (sqrt_le_left hr.le).mpr hu
  have hdiff : r - √a ≤ r ^ 3 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      (r - √a) * r ≤ (r - √a) * (r + √a) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqrt_nonneg _)) (sub_nonneg.mpr huu)
      _ = r ^ 2 - a := by rw [mul_comm, ← sq_sub_sq, sq_sqrt ha.le]
      _ ≤ r ^ 3 * r := by linarith only [he]
  have h₀ : 0 ≤ √a / 2 := by positivity
  have h₁ := green_arsinh_upper h₀
  have h₂ := green_arsinh_error h₀
  have h₃ := green_arsinh_lower
    (show √a / 2 ∈ Icc (0 : ℝ) 4 from ⟨h₀, by linarith only [huu, hr₈]⟩)
  have hc : (√a / 2) ^ 3 ≤ r ^ 3 / 8 := by
    calc
      (√a / 2) ^ 3 ≤ (r / 2) ^ 3 := pow_le_pow_left₀ h₀ (by linarith only [huu]) 3
      _ = _ := by ring
  exact ⟨by linarith only [hul, h₃], by linarith only [huu, h₁],
    by linarith only [h₂, hc, hdiff, pow_nonneg hr.le 3]⟩

private theorem green_slice_amplitude {r a : ℝ} (hr : 0 < r)
    (hl : r ^ 2 / 4 ≤ a) (hu : a ≤ r ^ 2) (he : r ^ 2 - a ≤ r ^ 4) :
    |(2 * √a * √(1 + a / 4))⁻¹ - (2 * r)⁻¹| ≤ 2 * r := by
  have ha : 0 < a := (by positivity : 0 < r ^ 2 / 4).trans_le hl
  let u := √a
  let s := √(1 + a / 4)
  have hu₀ : 0 < u := sqrt_pos.2 ha
  have hul : r / 2 ≤ u := (le_sqrt (by positivity) ha.le).mpr (by linarith only [hl])
  have huu : u ≤ r := (sqrt_le_left hr.le).mpr hu
  have hsl : 1 ≤ s := one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have hsu : s ≤ 1 + a / 4 := (sqrt_le_left (by positivity)).mpr (by
    nlinarith only [ha.le, sq_nonneg a])
  have hs₀ : 0 < s := zero_lt_one.trans_le hsl
  have hdiff : r - u ≤ r ^ 3 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    calc
      (r - u) * r ≤ (r - u) * (r + u) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu₀.le) (sub_nonneg.mpr huu)
      _ = r ^ 2 - a := by
        rw [mul_comm, ← sq_sub_sq]
        change r ^ 2 - (√a) ^ 2 = _
        rw [sq_sqrt ha.le]
      _ ≤ r ^ 3 * r := by linarith only [he]
  have hdist : |r - u * s| ≤ 2 * r ^ 3 := by
    rw [show r - u * s = (r - u) - u * (s - 1) by ring]
    apply (abs_sub_le (r - u) 0 (u * (s - 1))).trans
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr huu),
      abs_of_nonneg (mul_nonneg hu₀.le (sub_nonneg.mpr hsl))]
    have h : u * (s - 1) ≤ r * (r ^ 2 / 4) :=
      mul_le_mul huu (by linarith only [hsu, hu]) (sub_nonneg.mpr hsl) hr.le
    linarith only [hdiff, h, pow_nonneg hr.le 3]
  have hb : r ≤ 2 * u * s := (by linarith only [hul] : r ≤ 2 * u).trans
    (le_mul_of_one_le_right (by positivity) hsl)
  change |(2 * u * s)⁻¹ - (2 * r)⁻¹| ≤ _
  rw [show (2 * u * s)⁻¹ - (2 * r)⁻¹ = (r - u * s) / ((2 * u * s) * r) by
      field_simp [hu₀.ne', hs₀.ne', hr.ne']
    , abs_div, abs_of_pos (by positivity : 0 < (2 * u * s) * r), div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * r ^ 3 := hdist
    _ = (2 * r) * (r * r) := by ring
    _ ≤ _ := by gcongr

private theorem green_slice_exp_sub {m k r : ℝ} (hm : 0 ≤ m) (hk : k ≤ r) :
    0 ≤ exp (-m * k) - exp (-m * r) ∧
      exp (-m * k) - exp (-m * r) ≤ exp (-m * k) * (m * (r - k)) := by
  have he : exp (-m * r) = exp (-m * k) * exp (-(m * (r - k))) := by
    rw [← exp_add]
    congr 1
    ring
  refine ⟨sub_nonneg.mpr (exp_le_exp.mpr
    (by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hk)])), ?_⟩
  rw [he, ← mul_one_sub]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [one_sub_le_exp_neg (m * (r - k))]) (exp_nonneg _)

/-- The exponential decay rate of the one-coordinate transform. -/
@[expose] noncomputable def sliceRate (q : ℝ) : ℝ := 2 * Real.arsinh |Real.sin (q / 2)|

/-- The amplitude of the one-coordinate transform. -/
@[expose] noncomputable def sliceAmplitude (q : ℝ) : ℝ :=
  (4 * |Real.sin (q / 2)| * Real.sqrt (1 + |Real.sin (q / 2)| ^ 2))⁻¹

theorem sliceMultiplier_rate_amplitude (m q : ℝ) :
    sliceMultiplier m q = Real.exp (-m * sliceRate q) * sliceAmplitude q := by
  simp only [sliceMultiplier, sliceRate, sliceAmplitude, div_eq_mul_inv]
  congr 2
  ring

private theorem slice_symbol_bounds (q : ℝ) (hq : |q| ≤ Real.pi) (hq₀ : q ≠ 0) :
    |q| / 10 ≤ sliceRate q ∧ sliceRate q ≤ |q| ∧
      |q| - sliceRate q ≤ 2 * |q| ^ 3 ∧
      |sliceAmplitude q - (2 * |q|)⁻¹| ≤ 2 * |q| := by
  let r := |q|
  let a := 4 * Real.sin (q / 2) ^ 2
  have hr : 0 < r := abs_pos.mpr hq₀
  have hrl : r / 2 ≤ 2 * |Real.sin (q / 2)| := by
    have h := abs_le_pi_mul_sin_half hq
    nlinarith only [h,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (Real.sin (q / 2)))]
  have hl : r ^ 2 / 4 ≤ a := by
    have h := pow_le_pow_left₀ (by positivity) hrl 2
    rw [mul_pow, sq_abs] at h
    dsimp [a]
    nlinarith only [h]
  have hru : |Real.sin (q / 2)| ≤ r / 2 := by
    simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (Real.abs_sin_le_abs (x := q / 2))
  have hu : a ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hru 2
    rw [sq_abs] at h
    dsimp [a]
    nlinarith only [h]
  have he : r ^ 2 - a ≤ r ^ 4 := by
    let t := q / 2
    have hb : |q / 2 - Real.sin (q / 2)| ≤ r ^ 3 / 48 := by
      have h := Real.abs_sub_sin_le t
      rw [show |t| = r / 2 by simp [t, r, abs_div]] at h
      nlinarith only [h]
    have hc : |q / 2 + Real.sin (q / 2)| ≤ r := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hru]
    have hd := mul_le_mul hb hc (abs_nonneg _) (by positivity)
    have heq : r ^ 2 - a = 4 * ((q / 2 - Real.sin (q / 2)) *
        (q / 2 + Real.sin (q / 2))) := by dsimp [a, r]; rw [sq_abs]; ring
    rw [heq]
    have he := le_abs_self ((q / 2 - Real.sin (q / 2)) * (q / 2 + Real.sin (q / 2)))
    rw [abs_mul] at he
    nlinarith only [he, hd, pow_nonneg hr.le 4]
  have hroot : Real.sqrt a = 2 * |Real.sin (q / 2)| := by
    dsimp [a]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hRate : 2 * Real.arsinh (Real.sqrt a / 2) = sliceRate q := by
    rw [hroot, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  have hAmp : (2 * Real.sqrt a * Real.sqrt (1 + a / 4))⁻¹ = sliceAmplitude q := by
    rw [hroot, show a / 4 = |Real.sin (q / 2)| ^ 2 by dsimp [a]; rw [sq_abs]; ring]
    unfold sliceAmplitude
    congr 1
    ring
  have h₁ := green_slice_rate hr (show r ≤ 8 by linarith [Real.pi_lt_four]) hl hu he
  rw [hRate] at h₁
  have h₂ := green_slice_amplitude hr hl hu he
  rw [hAmp] at h₂
  exact ⟨h₁.1, h₁.2.1, h₁.2.2, h₂⟩

theorem sliceMultiplier_error (m q : ℝ) (hm : 0 ≤ m) (hq : |q| ≤ Real.pi)
    (hq₀ : q ≠ 0) :
    |sliceMultiplier m q - Real.exp (-m * |q|) / (2 * |q|)| ≤
      (2 * |q| + m * |q| ^ 2) * Real.exp (-(m / 10) * |q|) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := slice_symbol_bounds q hq hq₀
  let r := |q|
  let k := sliceRate q
  have hr : 0 < r := abs_pos.mpr hq₀
  have hex := green_slice_exp_sub (m := m) hm h₂
  have hExp : Real.exp (-m * k) ≤ Real.exp (-(m / 10) * r) :=
    exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h₁ hm])
  rw [sliceMultiplier_rate_amplitude, div_eq_mul_inv,
    show Real.exp (-m * k) * sliceAmplitude q - Real.exp (-m * r) * (2 * r)⁻¹ =
      Real.exp (-m * k) * (sliceAmplitude q - (2 * r)⁻¹) +
        (Real.exp (-m * k) - Real.exp (-m * r)) * (2 * r)⁻¹ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (exp_nonneg _), abs_of_nonneg hex.1,
    abs_of_nonneg (by positivity : 0 ≤ (2 * r)⁻¹)]
  calc
    _ ≤ Real.exp (-m * k) * (2 * r) +
        (Real.exp (-m * k) * (m * (2 * r ^ 3))) * (2 * r)⁻¹ := by
      apply add_le_add (mul_le_mul_of_nonneg_left h₄ (exp_nonneg _))
      exact mul_le_mul_of_nonneg_right
        (hex.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hm) (exp_nonneg _)))
        (by positivity)
    _ = (2 * r + m * r ^ 2) * Real.exp (-m * k) := by field_simp [hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)

private theorem sliceMultiplier_le (m q : ℝ) (hm : 0 ≤ m) (hq : |q| ≤ Real.pi)
    (hq₀ : q ≠ 0) :
    |sliceMultiplier m q| ≤ Real.exp (-(m / 10) * |q|) / |q| := by
  have hr : 0 < |q| := abs_pos.mpr hq₀
  have hb : |q| ≤ 4 * |Real.sin (q / 2)| := by
    have h := abs_le_pi_mul_sin_half hq
    nlinarith only [h,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (Real.sin (q / 2)))]
  have hs : 1 ≤ Real.sqrt (1 + |Real.sin (q / 2)| ^ 2) := by
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hD := hb.trans (le_mul_of_one_le_right (by positivity) hs)
  have hRate := (slice_symbol_bounds q hq hq₀).1
  have he : Real.exp (-m * sliceRate q) ≤ Real.exp (-(m / 10) * |q|) :=
    exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hRate hm])
  have hA : 0 ≤ sliceAmplitude q := by unfold sliceAmplitude; positivity
  have hi : sliceAmplitude q ≤ |q|⁻¹ := by
    unfold sliceAmplitude
    exact inv_le_inv₀ (hr.trans_le hD) hr |>.mpr hD
  rw [sliceMultiplier_rate_amplitude, abs_mul, abs_of_nonneg (exp_nonneg _), abs_of_nonneg hA,
    div_eq_mul_inv]
  exact mul_le_mul he hi hA (exp_nonneg _)

private theorem exp_taylor_bounded (t : ℝ) (ht : |t| ≤ 4) :
    |Real.exp t - 1 - t| ≤ (Real.exp 4 + 5) * t ^ 2 := by
  by_cases h : |t| ≤ 1
  · exact (Real.abs_exp_sub_one_sub_id_le h).trans
      (le_mul_of_one_le_left (sq_nonneg t) (by linarith [Real.exp_pos 4]))
  · have hv : 1 ≤ t ^ 2 := by
      have hv := pow_le_pow_left₀ zero_le_one (le_of_not_ge h) 2
      simpa only [one_pow, sq_abs] using hv
    calc
      _ ≤ |Real.exp t| + |1 - (-t)| := by
        rw [show Real.exp t - 1 - t = Real.exp t - (1 - (-t)) by ring]
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (Real.exp t) 0 (1 - (-t))
      _ ≤ Real.exp 4 + 5 := by
        rw [abs_of_pos (Real.exp_pos _), sub_neg_eq_add]
        exact add_le_add (Real.exp_le_exp.mpr ((le_abs_self _).trans ht))
          ((abs_add_le (1 : ℝ) t).trans (by linarith only [ht, abs_one (α := ℝ)]))
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hv

private theorem normal_window_error (d q : ℝ) (hd : |d| = 1) (hq : |q| ≤ Real.pi) (hq₀ : q ≠ 0) :
    |Real.exp (-d * sliceRate q) - 1 + d * (|q|)| ≤ (Real.exp 4 + 13) * |q| ^ 2 := by
  let r := |q|
  let k := sliceRate q
  have hr : 0 ≤ r := abs_nonneg q
  obtain ⟨h₁, h₂, h₃, _⟩ := slice_symbol_bounds q hq hq₀
  have hk : 0 ≤ k := by dsimp [k]; linarith only [h₁, hr]
  have ht : |-d * k| ≤ 4 := by
    rw [abs_mul, abs_neg, hd, abs_of_nonneg hk, one_mul]
    exact h₂.trans (hq.trans Real.pi_lt_four.le)
  have hT := exp_taylor_bounded (-d * k) ht
  have hD : d ^ 2 = 1 := by rw [← sq_abs, hd, one_pow]
  have hT' : |Real.exp (-d * k) - 1 - (-d * k)| ≤ (Real.exp 4 + 5) * r ^ 2 := by
    refine hT.trans ?_
    rw [mul_pow, neg_sq, hD, one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk h₂ 2) (by positivity)
  change |Real.exp (-d * k) - 1 + d * r| ≤ _
  rw [show Real.exp (-d * k) - 1 + d * r =
    (Real.exp (-d * k) - 1 - (-d * k)) + d * (r - k) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hd, one_mul, abs_of_nonneg (sub_nonneg.mpr h₂)]
  have hr' : r ≤ 4 := hq.trans Real.pi_lt_four.le
  have h := mul_le_mul_of_nonneg_right hr' (sq_nonneg r)
  nlinarith only [h, hT', h₃]

private theorem cos_mul_abs (n q : ℝ) : Real.cos (n * |q|) = Real.cos (n * q) := by
  rcases le_or_gt 0 q with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, mul_neg, Real.cos_neg]

private theorem tangential_window_error (d n q : ℝ) (hd : |d| = 1) (hq : |q| ≤ Real.pi) :
    |Real.cos ((n + d) * q) - Real.cos (n * q) + d * |q| * Real.sin (n * |q|)| ≤
      2 * |q| ^ 2 := by
  let r := |q|
  let t := d * r
  let A := n * r
  rw [← cos_mul_abs (n + d) q, ← cos_mul_abs n q]
  change |Real.cos ((n + d) * r) - Real.cos A + t * Real.sin A| ≤ _
  rw [add_mul, Real.cos_add]
  change |Real.cos A * Real.cos t - Real.sin A * Real.sin t - Real.cos A + t * Real.sin A| ≤ _
  rw [show Real.cos A * Real.cos t - Real.sin A * Real.sin t - Real.cos A + t * Real.sin A =
    Real.cos A * (Real.cos t - 1) + Real.sin A * (t - Real.sin t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hC : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one t])]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := t)]
  have he : |t| = r := by dsimp [t]; rw [abs_mul, hd, abs_of_nonneg (abs_nonneg q), one_mul]
  have hT : t ^ 2 = r ^ 2 := by rw [← sq_abs, he]
  have hv := mul_le_mul_of_nonneg_right (hq.trans Real.pi_lt_four.le) (sq_nonneg r)
  calc
    _ ≤ t ^ 2 / 2 + |t| ^ 3 / 6 := by
      exact add_le_add
        ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hC)
        ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
          (Real.abs_sub_sin_le _))
    _ ≤ _ := by rw [hT, he]; nlinarith only [hv, sq_nonneg r]

private theorem slice_window_error (m q w v A : ℝ) (hm : 0 ≤ m) (hq : |q| ≤ Real.pi)
    (hq₀ : q ≠ 0) (hA : 0 ≤ A) (hv : |v| ≤ |q|) (hw : |w - v| ≤ A * |q| ^ 2) :
    |sliceMultiplier m q * w - (Real.exp (-m * |q|) / (2 * |q|)) * v| ≤
      ((A + 8) * |q| + 4 * m * |q| ^ 2) * Real.exp (-(m / 10) * |q|) := by
  let r := |q|
  let E := Real.exp (-(m / 10) * r)
  let T := Real.exp (-m * r) / (2 * r)
  let S := sliceMultiplier m q
  have hr : 0 < r := abs_pos.mpr hq₀
  change |S * w - T * v| ≤ _
  rw [show S * w - T * v = S * (w - v) + (S - T) * v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hS := sliceMultiplier_le m q hm hq hq₀
  have hD := sliceMultiplier_error m q hm hq hq₀
  have hR : r ≤ 4 := hq.trans Real.pi_lt_four.le
  have hB : (2 * r + m * r ^ 2) * r ≤ 8 * r + 4 * m * r ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 * r + m * r ^ 2 by positivity)]
  calc
    _ ≤ (E / r) * (A * r ^ 2) + ((2 * r + m * r ^ 2) * E) * r :=
      add_le_add (mul_le_mul hS hw (abs_nonneg _) (by positivity))
        (mul_le_mul hD hv (abs_nonneg _) (by positivity))
    _ = (A * r) * E + ((2 * r + m * r ^ 2) * r) * E := by field_simp [hr.ne']
    _ ≤ _ := by
      calc
        _ ≤ (A * r) * E + (8 * r + 4 * m * r ^ 2) * E :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hB (exp_nonneg _))
        _ = _ := by ring

/-- Angular-slice error for a step in the integrated coordinate. -/
theorem normal_slice_error (m n d q : ℝ) (hm : 0 ≤ m) (hd : |d| = 1)
    (hq : |q| ≤ Real.pi) (hq₀ : q ≠ 0) :
    |Real.cos (n * q) * (sliceMultiplier (m + d) q - sliceMultiplier m q) -
      (-(d / 2) * (Real.exp (-m * |q|) * Real.cos (n * |q|)))| ≤
      ((Real.exp 4 + 21) * |q| + 4 * m * |q| ^ 2) * Real.exp (-(m / 10) * |q|) := by
  let r := |q|
  let w := Real.exp (-d * sliceRate q) - 1
  let v := -d * r
  have hr : 0 < r := abs_pos.mpr hq₀
  have hv : |v| ≤ r := by dsimp [v]; rw [abs_mul, abs_neg, hd, one_mul, abs_of_pos hr]
  have hw : |w - v| ≤ (Real.exp 4 + 13) * r ^ 2 := by
    simpa only [w, v, neg_mul, sub_neg_eq_add] using normal_window_error d q hd hq hq₀
  have he : sliceMultiplier (m + d) q - sliceMultiplier m q = sliceMultiplier m q * w := by
    rw [sliceMultiplier_rate_amplitude, sliceMultiplier_rate_amplitude]
    rw [show -(m + d) * sliceRate q = -m * sliceRate q + (-d * sliceRate q) by ring, exp_add]
    dsimp [w]
    ring
  rw [he, ← cos_mul_abs n q]
  have hEq : -(d / 2) * (Real.exp (-m * r) * Real.cos (n * r)) =
      Real.cos (n * r) * (Real.exp (-m * r) / (2 * r) * v) := by
    dsimp [v]
    field_simp [hr.ne']
  rw [show |q| = r from rfl, hEq, ← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
  convert slice_window_error m q w v (Real.exp 4 + 13) hm hq hq₀ (by positivity) hv hw using 1
  ring

/-- Angular-slice error for a step in the retained coordinate. -/
theorem tangential_slice_error (m n d q : ℝ) (hm : 0 ≤ m) (hd : |d| = 1)
    (hq : |q| ≤ Real.pi) (hq₀ : q ≠ 0) :
    |(Real.cos ((n + d) * q) - Real.cos (n * q)) * sliceMultiplier m q -
      (-(d / 2) * (Real.exp (-m * |q|) * Real.sin (n * |q|)))| ≤
      ((Real.exp 4 + 21) * |q| + 4 * m * |q| ^ 2) * Real.exp (-(m / 10) * |q|) := by
  let r := |q|
  let w := Real.cos ((n + d) * q) - Real.cos (n * q)
  let v := -d * r * Real.sin (n * r)
  have hr : 0 < r := abs_pos.mpr hq₀
  have hv : |v| ≤ r := by
    dsimp [v]
    rw [abs_mul, abs_mul, abs_neg, hd, one_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _)
  have hw : |w - v| ≤ (Real.exp 4 + 13) * r ^ 2 := by
    have h := tangential_window_error d n q hd hq
    apply (show |w - v| ≤ 2 * r ^ 2 by
      simpa only [w, v, neg_mul, sub_neg_eq_add, r] using h).trans
    gcongr
    linarith only [Real.exp_pos 4]
  have hEq : -(d / 2) * (Real.exp (-m * r) * Real.sin (n * r)) =
      (Real.exp (-m * r) / (2 * r)) * v := by
    dsimp [v]
    field_simp [hr.ne']
  rw [show |q| = r from rfl, hEq, mul_comm (Real.cos ((n + d) * q) - Real.cos (n * q))]
  change |sliceMultiplier m q * w - (Real.exp (-m * r) / (2 * r)) * v| ≤ _
  convert slice_window_error m q w v (Real.exp 4 + 13) hm hq hq₀ (by positivity) hv hw using 1
  ring

end SigmaModel.Bg.GreenBounds
