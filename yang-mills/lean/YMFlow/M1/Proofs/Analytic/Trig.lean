module

public import YMFlow.M1.Proofs.Analytic.Sigma
public import YMFlow.M1.Defs.Fourier
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Elementary estimates (helper of Analytic)

`Re 4 sin²(u/2) ≥ 4 sin²(x/2) - 2y²` for `u = x + iy`, `|y| ≤ 1` (note:860); the lower bound on
`|sin x|` at the aliases `z ≠ 0`; `|4ℓ² sin²(w/2ℓ) - w²| ≤ |w|⁴/8` (note:862); products of numbers
close to one.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow

theorem cosh_sub_one_le {y : ℝ} (hy : |y| ≤ 1) : Real.cosh y - 1 ≤ y ^ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le hy
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rwa [abs_neg])
  rw [Real.cosh_eq]
  have := (abs_le.1 h1).2
  have := (abs_le.1 h2).2
  nlinarith

theorem four_sin_sq_eq (u : ℂ) : 4 * Complex.sin (u / 2) ^ 2 = 2 - 2 * Complex.cos u := by
  have h1 := Complex.cos_two_mul (u / 2)
  rw [show 2 * (u / 2) = u by ring] at h1
  have h2 := Complex.sin_sq_add_cos_sq (u / 2)
  linear_combination 4 * h2 + 2 * h1

theorem re_cos (x y : ℝ) : (Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)).re =
    Real.cos x * Real.cosh y := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]

/-- `Re 4 sin²(u/2) ≥ 4 sin²(x/2) - 2y²` for `|Im u| ≤ 1` (note:860). -/
theorem re_four_sin_sq_ge (u : ℂ) (hy : |u.im| ≤ 1) :
    4 * Real.sin (u.re / 2) ^ 2 - 2 * u.im ^ 2 ≤ (4 * Complex.sin (u / 2) ^ 2).re := by
  rw [four_sin_sq_eq]
  have hu : u = (u.re : ℂ) + (u.im : ℂ) * Complex.I := (Complex.re_add_im u).symm
  have hre : (2 - 2 * Complex.cos u).re = 2 - 2 * (Real.cos u.re * Real.cosh u.im) := by
    rw [Complex.sub_re, Complex.mul_re]
    conv_lhs => rw [hu]
    rw [re_cos]
    simp
  rw [hre]
  have hc := cosh_sub_one_le hy
  have hc0 : 0 ≤ Real.cosh u.im - 1 := by linarith [Real.one_le_cosh u.im]
  have hcos : Real.cos u.re = 1 - 2 * Real.sin (u.re / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (u.re / 2)
    rw [show 2 * (u.re / 2) = u.re by ring] at h1
    have h2 := Real.sin_sq_add_cos_sq (u.re / 2)
    linear_combination h1 + 2 * h2
  have hcl := Real.cos_le_one u.re
  nlinarith

/-- At an alias `z` with `1 ≤ |z| ≤ h` and `|Re w| ≤ 3π/2`, `x = Re(w + 2πz)/(2ℓ)` satisfies
`π|z|/(4ℓ) ≤ |x| ≤ 7π/12` (note:856). -/
theorem alias_x_bounds (h : ℕ) (z : ℤ) (hz1 : (1 : ℝ) ≤ |(z : ℝ)|) (hzh : |(z : ℝ)| ≤ h)
    (a : ℝ) (ha : |a| ≤ 3 * Real.pi / 2) :
    Real.pi * |(z : ℝ)| / (4 * (2 * h + 1)) ≤ |(a + 2 * Real.pi * z) / (2 * (2 * h + 1))| ∧
      |(a + 2 * Real.pi * z) / (2 * (2 * h + 1))| ≤ 7 * Real.pi / 12 := by
  have hpi3 := Real.pi_gt_three
  have hh1 : (1 : ℝ) ≤ h := hz1.trans hzh
  set L : ℝ := 2 * h + 1 with hLdef
  have hL3 : 3 ≤ L := by rw [hLdef]; linarith
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * L)]
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : 2 * Real.pi * |(z : ℝ)| - |a| ≤ |a + 2 * Real.pi * z| := by
      have := abs_sub_abs_le_abs_sub (2 * Real.pi * (z : ℝ)) (-a)
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi), abs_neg] at this
      have e : 2 * Real.pi * (z : ℝ) - -a = a + 2 * Real.pi * z := by ring
      rw [e] at this; linarith
    have h2 : Real.pi * |(z : ℝ)| / 2 ≤ |a + 2 * Real.pi * z| := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 4 * L)
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    have h1 : |a + 2 * Real.pi * z| ≤ |a| + 2 * Real.pi * |(z : ℝ)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
    nlinarith

/-- `4 sin²(x/2) ≥ c z²/ℓ²` at the alias `z` of a centred cube, `c = 25π²/576` (note:860). -/
theorem alias_sin_sq_ge (h : ℕ) (z : ℤ) (hz : |z| ≤ h) (a : ℝ) (ha : |a| ≤ 3 * Real.pi / 2) :
    25 * Real.pi ^ 2 / 576 * (z : ℝ) ^ 2 / (2 * h + 1) ^ 2 ≤
      4 * Real.sin ((a + 2 * Real.pi * z) / (2 * h + 1) / 2) ^ 2 := by
  by_cases hzz : z = 0
  · subst hzz; simp only [Int.cast_zero]; norm_num; positivity
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hzz
    exact_mod_cast this
  have hzh : |(z : ℝ)| ≤ h := by exact_mod_cast hz
  have e : (a + 2 * Real.pi * z) / (2 * h + 1) / 2 = (a + 2 * Real.pi * z) / (2 * (2 * h + 1)) := by
    rw [div_div, mul_comm (2 * (h : ℝ) + 1) 2]
  rw [e]
  obtain ⟨hlo, hhi⟩ := alias_x_bounds h z hz1 hzh a ha
  have hs := abs_sin_ge hhi
  have hL : (0 : ℝ) < 2 * h + 1 := by positivity
  have h1 : 5 / 12 * (Real.pi * |(z : ℝ)| / (4 * (2 * h + 1))) ≤
      |Real.sin ((a + 2 * Real.pi * z) / (2 * (2 * h + 1)))| :=
    le_trans (by nlinarith) hs
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [sq_abs] at h2
  have e2 : (5 / 12 * (Real.pi * |(z : ℝ)| / (4 * (2 * h + 1)))) ^ 2 =
      25 * Real.pi ^ 2 / 576 * (z : ℝ) ^ 2 / (2 * h + 1) ^ 2 / 4 := by
    calc (5 / 12 * (Real.pi * |(z : ℝ)| / (4 * (2 * h + 1)))) ^ 2 =
        25 * Real.pi ^ 2 / 576 * |(z : ℝ)| ^ 2 / (2 * h + 1) ^ 2 / 4 := by field_simp; ring
      _ = _ := by rw [sq_abs]
  rw [e2] at h2
  linarith

/-- `|4ℓ² sin²(w/2ℓ) - w²| ≤ |w|⁴/8` for `|w| ≤ 1`, `ℓ ≥ 1` (note:862). -/
theorem four_ell_sin_sq (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖(ℓ : ℂ) ^ 2 * (4 * Complex.sin (w / (2 * ℓ)) ^ 2) - w ^ 2‖ ≤ ‖w‖ ^ 4 / 8 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  set u := w / ℓ with hu
  have hun : ‖u‖ = ‖w‖ / ℓ := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hu1 : ‖u‖ ≤ 1 := by rw [hun, div_le_one (by linarith)]; linarith
  have e : (ℓ : ℂ) ^ 2 * (4 * Complex.sin (w / (2 * ℓ)) ^ 2) - w ^ 2 =
      -2 * (ℓ : ℂ) ^ 2 * (Complex.cos u - (1 - u ^ 2 / 2)) := by
    have : w / (2 * ℓ) = u / 2 := by rw [hu]; ring
    rw [this, four_sin_sq_eq, hu]
    field_simp
    ring
  rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hb := Complex.cos_bound hu1
  rw [hun] at hb
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  calc 2 * ℓ ^ 2 * ‖Complex.cos u - (1 - u ^ 2 / 2)‖ ≤ 2 * ℓ ^ 2 * ((‖w‖ / ℓ) ^ 4 * (5 / 96)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ‖w‖ ^ 4 * (5 / 48) / ℓ ^ 2 := by field_simp; ring
    _ ≤ ‖w‖ ^ 4 / 8 := by
        rw [div_le_div_iff₀ hℓ2 (by norm_num)]
        have h4 := pow_nonneg (norm_nonneg w) 4
        have h5 : 1 ≤ ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h5 h4]

/-! ## Products of numbers close to one -/

theorem norm_mul_sub_one (a b : ℂ) : ‖a * b - 1‖ ≤ ‖a‖ * ‖b - 1‖ + ‖a - 1‖ := by
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]

theorem norm_prod_sub_one {ι : Type*} (s : Finset ι) (a : ι → ℂ) {B ε : ℝ} (hB : 1 ≤ B)
    (hε : 0 ≤ ε) (ha : ∀ i ∈ s, ‖a i‖ ≤ B) (ha1 : ∀ i ∈ s, ‖a i - 1‖ ≤ ε) :
    ‖∏ i ∈ s, a i‖ ≤ B ^ s.card ∧ ‖∏ i ∈ s, a i - 1‖ ≤ s.card * B ^ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hja := ha j (Finset.mem_insert_self j s)
    have hja1 := ha1 j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hB0 : 0 ≤ B := by linarith
    have hBs : 1 ≤ B ^ s.card := one_le_pow₀ hB
    constructor
    · rw [norm_mul, pow_succ']
      exact mul_le_mul hja ih1 (norm_nonneg _) hB0
    · refine (norm_mul_sub_one _ _).trans ?_
      have h1 : ‖a j‖ * ‖∏ i ∈ s, a i - 1‖ ≤ B * (s.card * B ^ s.card * ε) :=
        mul_le_mul hja ih2 (norm_nonneg _) hB0
      have hBB : 1 ≤ B ^ s.card * B := one_le_mul_of_one_le_of_one_le hBs hB
      have h2 : ε ≤ B ^ s.card * B * ε := le_mul_of_one_le_left hε hBB
      push_cast
      rw [pow_succ]
      calc ‖a j‖ * ‖∏ i ∈ s, a i - 1‖ + ‖a j - 1‖ ≤ B * (s.card * B ^ s.card * ε) + ε :=
            add_le_add h1 hja1
        _ ≤ (s.card + 1) * (B ^ s.card * B) * ε := by nlinarith

theorem norm_pow_sub_one (a : ℂ) (n : ℕ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε) (ha : ‖a‖ ≤ B)
    (ha1 : ‖a - 1‖ ≤ ε) : ‖a ^ n‖ ≤ B ^ n ∧ ‖a ^ n - 1‖ ≤ n * B ^ n * ε := by
  have := norm_prod_sub_one (Finset.range n) (fun _ => a) hB hε (fun _ _ => ha) (fun _ _ => ha1)
  simpa [Finset.prod_const, Finset.card_range] using this

end YMFlow.M1.Analytic
