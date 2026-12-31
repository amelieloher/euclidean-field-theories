module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M1.Defs.Aliases
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02

/-!
# The functions `σ_{ℓ,z}` (helper of Analytic)

The geometric sum, the quotient form of `σ_{ℓ,z}`, and the bounds of note:856:
`|σ_{ℓ,z}(w)| ≤ e^{|Im w|/2}`, `|σ_{ℓ,0}(w) - 1| ≤ |w|²/4` and `|σ_{ℓ,z}(w)| ≤ 14/(1+|z|)` for centred `z`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow

/-- The geometric sum: `ℓ D_ℓ(u) sin(u/2) = sin(ℓu/2)` for `ℓ = 2h+1`. -/
theorem dA_mul_sin (h : ℕ) (u : ℂ) :
    ((2 * h + 1 : ℕ) : ℂ) * dirichletAvg (2 * h + 1) u * Complex.sin (u / 2) =
      Complex.sin (((2 * h + 1 : ℕ) : ℂ) * u / 2) := by
  have hs := Lib.Torus.sum_range_eq h u
  have hg : (∑ n ∈ Finset.range (2 * h + 1), Complex.exp (Complex.I * (n : ℂ) * u)) *
      (Complex.exp (Complex.I * u) - 1) = Complex.exp (Complex.I * u) ^ (2 * h + 1) - 1 := by
    rw [← geom_sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_nat_mul]
    ring_nf
  rw [hs] at hg
  set E := Complex.exp (Complex.I * u / 2) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have e1 : Complex.exp (Complex.I * u) = E ^ 2 := by
    rw [hE, ← Complex.exp_nat_mul]; ring_nf
  have e2 : Complex.exp (Complex.I * (h : ℂ) * u) = E ^ (2 * h) := by
    rw [hE, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have e3 : ∀ x : ℂ, Complex.sin x = (Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I)) *
      Complex.I / 2 := fun x => rfl
  have e4 : Complex.exp (-(u / 2) * Complex.I) = E⁻¹ := by
    rw [hE, ← Complex.exp_neg]; ring_nf
  have e5 : Complex.exp (u / 2 * Complex.I) = E := by rw [hE]; ring_nf
  have e6 : Complex.exp (-(((2 * h + 1 : ℕ) : ℂ) * u / 2) * Complex.I) = (E ^ (2 * h + 1))⁻¹ := by
    rw [hE, ← Complex.exp_nat_mul, ← Complex.exp_neg]; push_cast; ring_nf
  have e7 : Complex.exp ((((2 * h + 1 : ℕ) : ℂ) * u / 2) * Complex.I) = E ^ (2 * h + 1) := by
    rw [hE, ← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [e3, e3, e4, e5, e6, e7]
  rw [e1, e2] at hg
  set D := dirichletAvg (2 * h + 1) u
  set L : ℂ := ((2 * h + 1 : ℕ) : ℂ)
  field_simp
  linear_combination (-E) * hg

theorem sin_add_int_mul_pi_c (x : ℂ) (z : ℤ) :
    Complex.sin (x + z * Real.pi) = (-1 : ℂ) ^ z * Complex.sin x := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have : x + ((n + 1 : ℤ) : ℂ) * Real.pi = (x + (n : ℂ) * Real.pi) + Real.pi := by push_cast; ring
    rw [this, Complex.sin_add_pi]
    push_cast at ih ⊢
    rw [ih, zpow_add_one₀ (by norm_num)]
    ring
  | pred n ih =>
    have : x + ((-(n : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = x + ((-(n : ℤ) : ℤ) : ℂ) * Real.pi := by
      push_cast; ring
    have h2 := Complex.sin_add_pi (x + ((-(n : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
    rw [this, ih] at h2
    rw [zpow_sub_one₀ (by norm_num)]
    linear_combination h2

theorem neg_one_zpow_mul_self (z : ℤ) : (-1 : ℂ) ^ z * (-1 : ℂ) ^ z = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
  norm_num

/-- The quotient form of `σ_{ℓ,z}` (note:817, 852). -/
theorem sigma_quot {ℓ : ℕ} (hℓ : Odd ℓ) (z : ℤ) (w : ℂ)
    (hne : Complex.sin ((w + 2 * Real.pi * z) / (2 * ℓ)) ≠ 0) :
    sigmaA ℓ z w = Complex.sin (w / 2) / (ℓ * Complex.sin ((w + 2 * Real.pi * z) / (2 * ℓ))) := by
  obtain ⟨h, rfl⟩ := Lib.Torus.odd_half hℓ
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [eq_div_iff (mul_ne_zero hL hne)]
  unfold sigmaA
  have key := dA_mul_sin h ((w + 2 * Real.pi * z) / ((2 * h + 1 : ℕ) : ℂ))
  have e1 : (w + 2 * Real.pi * z) / ((2 * h + 1 : ℕ) : ℂ) / 2 =
      (w + 2 * Real.pi * z) / (2 * ((2 * h + 1 : ℕ) : ℂ)) := by ring
  have e2 : ((2 * h + 1 : ℕ) : ℂ) * ((w + 2 * Real.pi * z) / ((2 * h + 1 : ℕ) : ℂ)) / 2 =
      w / 2 + z * Real.pi := by field_simp
  rw [e1, e2, sin_add_int_mul_pi_c] at key
  calc (-1 : ℂ) ^ z * dirichletAvg (2 * h + 1) ((w + 2 * Real.pi * z) / ((2 * h + 1 : ℕ) : ℂ)) *
        (((2 * h + 1 : ℕ) : ℂ) * Complex.sin ((w + 2 * Real.pi * z) / (2 * ((2 * h + 1 : ℕ) : ℂ))))
      = (-1 : ℂ) ^ z * (((2 * h + 1 : ℕ) : ℂ) *
          dirichletAvg (2 * h + 1) ((w + 2 * Real.pi * z) / ((2 * h + 1 : ℕ) : ℂ)) *
          Complex.sin ((w + 2 * Real.pi * z) / (2 * ((2 * h + 1 : ℕ) : ℂ)))) := by ring
    _ = Complex.sin (w / 2) := by
      rw [key, ← mul_assoc, neg_one_zpow_mul_self, one_mul]

/-! ## Bounds -/

theorem card_Ic (h : ℕ) : (Lib.Torus.Ic (2 * h + 1)).card = 2 * h + 1 := by
  unfold Lib.Torus.Ic
  rw [Int.card_Icc]
  have : (((2 * h + 1 : ℕ) : ℤ) - 1) / 2 = h := by push_cast; omega
  rw [this]
  omega

theorem abs_le_of_mem_Ic {h : ℕ} {n : ℤ} (hn : n ∈ Lib.Torus.Ic (2 * h + 1)) : |(n : ℝ)| ≤ h := by
  rw [Lib.Torus.mem_Ic rfl] at hn
  have : |n| ≤ (h : ℤ) := abs_le.2 hn
  exact_mod_cast this

theorem norm_exp_I_mul (n : ℤ) (u : ℂ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * u)‖ = Real.exp (-((n : ℝ) * u.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem dA_norm_le (h : ℕ) (u : ℂ) :
    ‖dirichletAvg (2 * h + 1) u‖ ≤ Real.exp (h * |u.im|) := by
  rw [Lib.Torus.dirichletAvg_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  rw [inv_mul_le_iff₀ hL]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ n ∈ Lib.Torus.Ic (2 * h + 1), ‖Complex.exp (Complex.I * (n : ℂ) * u)‖ ≤ Real.exp (h * |u.im|) :=
    fun n hn => by
      rw [norm_exp_I_mul]
      refine Real.exp_le_exp.2 ?_
      have h1 := abs_le_of_mem_Ic hn
      have h2 : -((n : ℝ) * u.im) ≤ |(n : ℝ)| * |u.im| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg u.im]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, card_Ic, nsmul_eq_mul]

theorem norm_neg_one_zpow (z : ℤ) : ‖(-1 : ℂ) ^ z‖ = 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]

/-- `|σ_{ℓ,z}(w)| ≤ e^{|Im w|/2}` (note:856). -/
theorem sigma_norm_le (h : ℕ) (z : ℤ) (w : ℂ) :
    ‖sigmaA (2 * h + 1) z w‖ ≤ Real.exp (|w.im| / 2) := by
  unfold sigmaA
  rw [norm_mul, norm_neg_one_zpow, one_mul]
  refine (dA_norm_le h _).trans (Real.exp_le_exp.2 ?_)
  have hL : (0 : ℝ) < 2 * h + 1 := by positivity
  have him : ((w + 2 * Real.pi * z) / ((2 * h + 1 : ℕ) : ℂ)).im = w.im / (2 * h + 1) := by
    rw [Complex.div_natCast_im]; simp
  rw [him, abs_div, abs_of_pos hL, mul_div_assoc']
  rw [div_le_div_iff₀ hL two_pos]
  nlinarith [abs_nonneg w.im]

theorem sum_Ic_cast (h : ℕ) : ∑ n ∈ Lib.Torus.Ic (2 * h + 1), (n : ℂ) = 0 := by
  have hsym : ∀ n ∈ Lib.Torus.Ic (2 * h + 1), -n ∈ Lib.Torus.Ic (2 * h + 1) := fun n hn => by
    rw [Lib.Torus.mem_Ic rfl] at hn ⊢; omega
  have e : ∑ n ∈ Lib.Torus.Ic (2 * h + 1), (n : ℂ) = ∑ n ∈ Lib.Torus.Ic (2 * h + 1), ((-n : ℤ) : ℂ) :=
    Finset.sum_nbij' (fun n => -n) (fun n => -n) hsym hsym (fun n _ => neg_neg n)
      (fun n _ => neg_neg n) fun n _ => by simp
  have e2 : ∑ n ∈ Lib.Torus.Ic (2 * h + 1), ((-n : ℤ) : ℂ) = -∑ n ∈ Lib.Torus.Ic (2 * h + 1), (n : ℂ) := by
    push_cast; rw [Finset.sum_neg_distrib]
  rw [e2] at e
  linear_combination e / 2

/-- `|σ_{ℓ,0}(w) - 1| ≤ |w|²/4` for `|w| ≤ 2` (note:856). -/
theorem sigma0_sub_one (h : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 2) :
    ‖sigmaA (2 * h + 1) 0 w - 1‖ ≤ ‖w‖ ^ 2 / 4 := by
  have hs : sigmaA (2 * h + 1) 0 w = dirichletAvg (2 * h + 1) (w / ((2 * h + 1 : ℕ) : ℂ)) := by
    simp [sigmaA]
  rw [hs]
  set u := w / ((2 * h + 1 : ℕ) : ℂ)
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hLr : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  have e : dirichletAvg (2 * h + 1) u - 1 = ((2 * h + 1 : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ Lib.Torus.Ic (2 * h + 1), (Complex.exp (Complex.I * (n : ℂ) * u) - 1 - Complex.I * (n : ℂ) * u) := by
    rw [Lib.Torus.dirichletAvg_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ n ∈ Lib.Torus.Ic (2 * h + 1), Complex.I * (n : ℂ) * u = 0 := by
      simp_rw [mul_comm Complex.I, mul_assoc, ← Finset.sum_mul, sum_Ic_cast, zero_mul]
    rw [h1, Finset.sum_const, card_Ic, nsmul_eq_mul, mul_one, sub_zero, mul_sub,
      inv_mul_cancel₀ hL]
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hLr]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ n ∈ Lib.Torus.Ic (2 * h + 1),
      ‖Complex.exp (Complex.I * (n : ℂ) * u) - 1 - Complex.I * (n : ℂ) * u‖ ≤ ‖w‖ ^ 2 / 4 := by
    intro n hn
    have hn' := abs_le_of_mem_Ic hn
    have hx : ‖Complex.I * (n : ℂ) * u‖ ≤ ‖w‖ / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, norm_div,
        Complex.norm_natCast]
      rw [mul_div_assoc', div_le_div_iff₀ hLr two_pos]
      push_cast
      nlinarith [norm_nonneg w]
    refine (Complex.norm_exp_sub_one_sub_id_le (hx.trans (by linarith))).trans ?_
    have h0 := norm_nonneg (Complex.I * (n : ℂ) * u)
    nlinarith
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, card_Ic, nsmul_eq_mul]

theorem norm_sin_le_exp (ζ : ℂ) : ‖Complex.sin ζ‖ ≤ Real.exp |ζ.im| := by
  have e : Complex.sin ζ = (Complex.exp (-ζ * Complex.I) - Complex.exp (ζ * Complex.I)) *
      Complex.I / 2 := rfl
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h1 : ‖Complex.exp (-ζ * Complex.I)‖ ≤ Real.exp |ζ.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ?_; simp [le_abs_self]
  have h2 : ‖Complex.exp (ζ * Complex.I)‖ ≤ Real.exp |ζ.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ?_; simp [neg_le_abs]
  have := norm_sub_le (Complex.exp (-ζ * Complex.I)) (Complex.exp (ζ * Complex.I))
  linarith

theorem abs_sin_le_norm_sin (ζ : ℂ) : |Real.sin ζ.re| ≤ ‖Complex.sin ζ‖ := by
  have e : Complex.sin ζ = Complex.sin ζ.re * Complex.cosh ζ.im +
      Complex.cos ζ.re * Complex.sinh ζ.im * Complex.I := by
    rw [← Complex.sin_add_mul_I, Complex.re_add_im]
  have hre : (Complex.sin ζ).re = Real.sin ζ.re * Real.cosh ζ.im := by
    rw [e]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [hre, abs_mul, abs_of_pos (Real.cosh_pos _)]
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh _)

theorem abs_sin_ge {x : ℝ} (hx : |x| ≤ 7 * Real.pi / 12) : 5 / 12 * |x| ≤ |Real.sin x| := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 7 * Real.pi / 12 → 5 / 12 * y ≤ Real.sin y := by
    intro y hy0 hy1
    by_cases hy : y ≤ Real.pi / 2
    · have h1 := Real.mul_le_sin hy0 hy
      have h2 : 5 / 12 * y ≤ 2 / Real.pi * y := by
        refine mul_le_mul_of_nonneg_right ?_ hy0
        rw [le_div_iff₀ Real.pi_pos]; nlinarith
      linarith
    · push Not at hy
      have h1 := Real.mul_le_sin (x := Real.pi - y) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at h1
      have h2 : 2 / Real.pi * (Real.pi - y) ≥ 5 / 6 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
      nlinarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact (key x h hx).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hx ⊢
    have := key (-x) (by linarith) hx
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- `|σ_{ℓ,z}(w)| ≤ 14/(1+|z|)` for centred `z`, `|Re w| ≤ 3π/2`, `|Im w| ≤ 1` (note:856). -/
theorem sigma_centred (h : ℕ) (z : ℤ) (hz : |z| ≤ h) (w : ℂ) (hre : |w.re| ≤ 3 * Real.pi / 2)
    (him : |w.im| ≤ 1) : ‖sigmaA (2 * h + 1) z w‖ ≤ 14 / (1 + |(z : ℝ)|) := by
  have hpi3 := Real.pi_gt_three
  have he : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h1 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hz0 : 0 ≤ |(z : ℝ)| := abs_nonneg _
  by_cases hzz : z = 0
  · subst hzz
    refine (sigma_norm_le h 0 w).trans ?_
    have : Real.exp (|w.im| / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    simp only [Int.cast_zero, abs_zero, add_zero]
    linarith
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hzz
    exact_mod_cast this
  have hzh : |(z : ℝ)| ≤ h := by exact_mod_cast hz
  have hh1 : (1 : ℝ) ≤ h := hz1.trans hzh
  set L : ℝ := 2 * h + 1 with hLdef
  have hL3 : 3 ≤ L := by rw [hLdef]; linarith
  have hLpos : 0 < L := by linarith
  set ζ : ℂ := (w + 2 * Real.pi * z) / (2 * ((2 * h + 1 : ℕ) : ℂ)) with hζ
  have hζre : ζ.re = (w.re + 2 * Real.pi * z) / (2 * L) := by
    rw [hζ, hLdef]
    have : (2 * ((2 * h + 1 : ℕ) : ℂ)) = (((2 * (2 * h + 1) : ℝ)) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_re]
    simp
  set x := ζ.re
  have hxlo : Real.pi * |(z : ℝ)| / (4 * L) ≤ |x| := by
    rw [hζre, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * L), div_le_div_iff₀ (by linarith)
      (by linarith)]
    have h1 : 2 * Real.pi * |(z : ℝ)| - |w.re| ≤ |w.re + 2 * Real.pi * z| := by
      have := abs_sub_abs_le_abs_sub (2 * Real.pi * (z : ℝ)) (-w.re)
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi), abs_neg] at this
      have e : 2 * Real.pi * (z : ℝ) - -w.re = w.re + 2 * Real.pi * z := by ring
      rw [e] at this; linarith
    have h2 : Real.pi * |(z : ℝ)| / 2 ≤ |w.re + 2 * Real.pi * z| := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 4 * L)
    nlinarith
  have hxhi : |x| ≤ 7 * Real.pi / 12 := by
    rw [hζre, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * L), div_le_iff₀ (by linarith)]
    have h1 : |w.re + 2 * Real.pi * z| ≤ |w.re| + 2 * Real.pi * |(z : ℝ)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  have hsx := abs_sin_ge hxhi
  have hsz : 5 / 12 * (Real.pi * |(z : ℝ)| / (4 * L)) ≤ ‖Complex.sin ζ‖ :=
    le_trans (by nlinarith) (hsx.trans (abs_sin_le_norm_sin ζ))
  have hpos : 0 < 5 / 12 * (Real.pi * |(z : ℝ)| / (4 * L)) := by positivity
  have hne : Complex.sin ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hsz; linarith
  rw [sigma_quot (by exact odd_two_mul_add_one h) z w hne, norm_div, norm_mul,
    Complex.norm_natCast]
  have hnum : ‖Complex.sin (w / 2)‖ ≤ 2 := by
    refine (norm_sin_le_exp _).trans (le_trans (Real.exp_le_exp.2 ?_) he)
    rw [Complex.div_ofNat_im, abs_div]; norm_num; linarith
  have hLc : ((2 * h + 1 : ℕ) : ℝ) = L := by rw [hLdef]; push_cast; ring
  rw [hLc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hden : L * (5 / 12 * (Real.pi * |(z : ℝ)| / (4 * L))) = 5 * Real.pi * |(z : ℝ)| / 48 := by
    field_simp; ring
  have := mul_le_mul_of_nonneg_left hsz hLpos.le
  rw [hden] at this
  nlinarith [norm_nonneg (Complex.sin (w / 2))]

end YMFlow.M1.Analytic
