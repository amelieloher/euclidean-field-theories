module

public import Phi44Eps.Statements.Foundations.FndA.LocalLimit
import Phi44Eps.Proofs.Foundations.HeatShape.Contour
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The local limit theorem for the walk on `ℤ`

The target is `lineHeatKernelLimit` (used for (e.scal.llt), `paper/phi44eps.tex`, line 3859). The kernel and the Gaussian are the integrals of
`e^{inw} e^{-2t(1-cos w)}` over `[-π,π]` and of `e^{inw} e^{-tw²}` over `ℝ`, on the line `w = θ + iτ` with `nτ = a|n|/√t`. The factor `e^{inw}` has the modulus
`e^{-a|n|/√t}`. The exponents differ by at most `C_a t|w|⁴`, and both have a real part at most `C_a - 4tθ²/π²`. So the integrands differ by at most
`e^{-a|n|/√t} C_a t⁻¹ e^{-2tθ²/π²}`, also for `|θ| > π`, where `t|w|⁴ ≥ 1`.
-/

public section

open MeasureTheory Complex

namespace Phi44Eps.Proofs

namespace HeatShape

private theorem norm_exp_sub_exp_le {x y : ℂ} {M : ℝ} (hx : x.re ≤ M) (hy : y.re ≤ M) :
    ‖cexp x - cexp y‖ ≤ Real.exp M * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := cexp) (s := {z : ℂ | z.re ≤ M}) (fun z _ => Complex.differentiableAt_exp)
    (fun z hz => by rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_exp.mpr hz) (convex_halfSpace_re_le M) hy hx

private theorem norm_cos_sub_le (w : ℂ) : ‖Complex.cos w - 1 + w ^ 2 / 2‖ ≤ ‖w‖ ^ 4 * Real.exp ‖w‖ := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (w * I) 4
  have h2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-w * I) 4
  rw [norm_mul, norm_I, mul_one] at h1
  rw [norm_mul, norm_I, mul_one, norm_neg] at h2
  have e : Complex.cos w - 1 + w ^ 2 / 2 =
      ((cexp (w * I) - ∑ m ∈ Finset.range 4, (w * I) ^ m / m.factorial) +
        (cexp (-w * I) - ∑ m ∈ Finset.range 4, (-w * I) ^ m / m.factorial)) / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Complex.cos]
    push_cast
    linear_combination (w ^ 2 / 2) * Complex.I_sq
  rw [e, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  exact (norm_add_le _ _).trans (by linarith)

/-- The bound of the real parts of the exponents. -/
private noncomputable def topConst (a : ℝ) : ℝ := a ^ 2 * Real.exp (a ^ 2 / 2)

/-- The constant of the comparison of the symbols. -/
private noncomputable def symbolConst (a : ℝ) : ℝ := 2 * Real.exp (Real.pi + a) * Real.exp (topConst a)

private theorem gaussian_exponent_le {a t τ : ℝ} (ht : 0 ≤ t) (hτ : t * τ ^ 2 = a ^ 2) (θ : ℝ) :
    (-((t : ℂ) * ((θ : ℂ) + τ * I) ^ 2)).re ≤ topConst a + -(4 * t / Real.pi ^ 2 * θ ^ 2) := by
  have hre : (-((t : ℂ) * ((θ : ℂ) + τ * I) ^ 2)).re = t * τ ^ 2 - t * θ ^ 2 := by
    simp [sq, Complex.mul_re, Complex.mul_im]; ring
  have h1 : a ^ 2 ≤ topConst a := le_mul_of_one_le_right (sq_nonneg a) (Real.one_le_exp (by positivity))
  have h4 : 4 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [Real.two_le_pi]
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ t * θ ^ 2)
  have h6 : 4 * t / Real.pi ^ 2 * θ ^ 2 = 4 / Real.pi ^ 2 * (t * θ ^ 2) := by ring
  rw [hre, hτ]; linarith

private theorem symbol_exponent_shift_le {a t τ : ℝ} (ht : 1 ≤ t) (hτ : t * τ ^ 2 = a ^ 2) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (-(2 * (t : ℂ) * (1 - Complex.cos ((θ : ℂ) + τ * I)))).re ≤ topConst a + -(4 * t / Real.pi ^ 2 * θ ^ 2) := by
  have hre : (-(2 * (t : ℂ) * (1 - Complex.cos ((θ : ℂ) + τ * I)))).re = -(2 * t * (1 - Real.cos θ * Real.cosh τ)) := by
    rw [Complex.cos_add_mul_I]
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have ht0 : 0 ≤ t := by linarith
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 0 ≤ Real.cosh τ - 1 := by linarith [Real.one_le_cosh τ]
  have h3 : 2 * t * (Real.cosh τ - 1) + -(2 * t * (1 - Real.cos θ)) - -(2 * t * (1 - Real.cos θ * Real.cosh τ)) =
      2 * (t * ((Real.cosh τ - 1) * (1 - Real.cos θ))) := by ring
  have h4 := mul_nonneg ht0 (mul_nonneg h2 h1)
  have h5 := cosh_shift_le ht hτ
  have h6 := symbol_exponent_le ht0 hθ
  rw [hre, topConst]; linarith

/-- The two symbols on the shifted line; the lattice symbol is cut off at `±π`. -/
private theorem norm_symbol_sub_le {a t τ : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (hτ : |τ| = a / √t) (θ : ℝ) :
    ‖(Set.Ioc (-Real.pi) Real.pi).indicator (fun θ : ℝ => heatSymbol t ((θ : ℂ) + τ * I)) θ - cexp (-((t : ℂ) * ((θ : ℂ) + τ * I) ^ 2))‖ ≤
      symbolConst a * quarticConst a / t * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hs4 : √t ^ 4 = t * t := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht0.le]; ring
  have hτa : |τ| ≤ a := by rw [hτ]; exact div_le_self ha.le (Real.one_le_sqrt.mpr ht)
  have hτ2 : t * τ ^ 2 = a ^ 2 := by rw [← sq_abs τ, hτ, div_pow, Real.sq_sqrt ht0.le]; field_simp
  set E : ℝ := Real.exp (-(4 * t / Real.pi ^ 2 * θ ^ 2)) with hE
  have hmain : symbolConst a * ((√t * |θ| + a) ^ 4 / t) * E ≤
      symbolConst a * quarticConst a / t * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
    have h := mul_le_mul_of_nonneg_left (quartic_mul_gaussian_le ha.le ht0.le θ)
      (by unfold symbolConst; positivity : 0 ≤ symbolConst a / t)
    calc _ = symbolConst a / t * ((√t * |θ| + a) ^ 4 * E) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  refine le_trans ?_ hmain
  by_cases hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi
  · have hθ' : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
    rw [Set.indicator_of_mem hθ, heatSymbol]
    set w : ℂ := (θ : ℂ) + τ * I with hw
    have hwn : ‖w‖ ≤ |θ| + |τ| := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have e1 : -(2 * (t : ℂ) * (1 - Complex.cos w)) - -((t : ℂ) * w ^ 2) = 2 * (t : ℂ) * (Complex.cos w - 1 + w ^ 2 / 2) := by ring
    have h1 := norm_exp_sub_exp_le (symbol_exponent_shift_le ht hτ2 hθ') (gaussian_exponent_le ht0.le hτ2 θ)
    rw [e1, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, Real.exp_add] at h1
    have h2 : ‖w‖ ^ 4 ≤ (√t * |θ| + a) ^ 4 / t / t := by
      have e2 : √t * |θ| + a = √t * (|θ| + |τ|) := by rw [hτ]; field_simp
      rw [e2, mul_pow, hs4, div_div, mul_div_cancel_left₀ _ (by positivity)]
      gcongr
    calc _ ≤ Real.exp (topConst a) * E * (2 * t * ‖Complex.cos w - 1 + w ^ 2 / 2‖) := h1
      _ ≤ Real.exp (topConst a) * E * (2 * t * ((√t * |θ| + a) ^ 4 / t / t * Real.exp (Real.pi + a))) := by
        gcongr
        refine (norm_cos_sub_le w).trans ?_
        gcongr
        linarith
      _ = _ := by rw [symbolConst]; field_simp
  · rw [Set.indicator_of_notMem hθ, zero_sub, norm_neg, Complex.norm_exp]
    have h1 : 1 ≤ |θ| := by
      by_contra hc
      have h2 := abs_lt.mp (not_le.mp hc)
      have h3 := Real.two_le_pi
      exact hθ ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have h2 : 1 ≤ (√t * |θ| + a) ^ 4 / t := by
      rw [le_div_iff₀ ht0, one_mul]
      calc t ≤ √t ^ 4 := by rw [hs4]; exact le_mul_of_one_le_left ht0.le ht
        _ ≤ (√t * |θ| + a) ^ 4 := by gcongr; exact (le_mul_of_one_le_right hs.le h1).trans (by linarith)
    have h3 : 1 ≤ 2 * Real.exp (Real.pi + a) := by linarith [Real.one_le_exp (by linarith [Real.pi_pos] : 0 ≤ Real.pi + a)]
    calc _ ≤ Real.exp (topConst a + -(4 * t / Real.pi ^ 2 * θ ^ 2)) := Real.exp_le_exp.mpr (gaussian_exponent_le ht0.le hτ2 θ)
      _ = 1 * Real.exp (topConst a) * 1 * E := by rw [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (Real.pi + a) * Real.exp (topConst a) * ((√t * |θ| + a) ^ 4 / t) * E := by gcongr
      _ = _ := by rw [symbolConst]

/-! ### The Gaussian on the shifted line -/

private theorem gaussian_shift_eq (t τ : ℝ) (n : ℤ) (θ : ℝ) :
    cexp (I * n * ((θ : ℂ) + τ * I)) * cexp (-((t : ℂ) * ((θ : ℂ) + τ * I) ^ 2)) =
      cexp (-(n * τ) + t * τ ^ 2) * (cexp (I * (n - 2 * t * τ) * θ) * cexp (-(t : ℂ) * (θ : ℂ) ^ 2)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  linear_combination ((n : ℂ) * τ - t * τ ^ 2) * Complex.I_sq

private theorem integrable_gaussian_shift {t : ℝ} (ht : 0 < t) (τ : ℝ) (n : ℤ) :
    Integrable fun θ : ℝ => cexp (I * n * ((θ : ℂ) + τ * I)) * cexp (-((t : ℂ) * ((θ : ℂ) + τ * I) ^ 2)) := by
  simp_rw [gaussian_shift_eq]
  refine Integrable.const_mul ?_ _
  refine (integrable_exp_neg_mul_sq ht).mono' (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
  rw [norm_mul, show I * ((n : ℂ) - 2 * t * τ) * θ = (((n - 2 * t * τ) * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, show -(t : ℂ) * (θ : ℂ) ^ 2 = ((-t * θ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

private theorem sqrt_pi_div_eq {t : ℝ} (ht : 0 < t) : √(Real.pi / t) = 2 * Real.pi * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
  have hpi := Real.pi_pos
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, eq_mul_inv_iff_mul_eq₀ (by positivity), ← Real.sqrt_mul (by positivity),
    show Real.pi / t * (4 * Real.pi * t) = (2 * Real.pi) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]

private theorem integral_gaussian_shift {t : ℝ} (ht : 0 < t) (τ : ℝ) (n : ℤ) :
    ∫ θ : ℝ, cexp (I * n * ((θ : ℂ) + τ * I)) * cexp (-((t : ℂ) * ((θ : ℂ) + τ * I) ^ 2)) =
      2 * (Real.pi : ℂ) * (((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-((n : ℝ) ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := fourierIntegral_gaussian (b := (t : ℂ)) (by simpa using ht) ((n : ℂ) - 2 * t * τ)
  simp_rw [gaussian_shift_eq]
  rw [integral_const_mul, h, mul_left_comm, ← Complex.exp_add]
  have e1 : -((n : ℂ) * τ) + t * τ ^ 2 + -((n : ℂ) - 2 * t * τ) ^ 2 / (4 * t) = ((-((n : ℝ) ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  have e2 : (Real.pi / (t : ℂ)) ^ (1 / 2 : ℂ) = ((√(Real.pi / t) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by have := Real.pi_pos; positivity)]; push_cast; rfl
  rw [e1, e2, sqrt_pi_div_eq ht]
  push_cast; ring

/-- The shift with the sign of `n`. -/
private theorem exists_shift (n : ℤ) {b : ℝ} (hb : 0 ≤ b) : ∃ τ : ℝ, |τ| = b ∧ (n : ℝ) * τ = b * |(n : ℝ)| := by
  rcases le_total 0 (n : ℝ) with h | h
  · exact ⟨b, abs_of_nonneg hb, by rw [abs_of_nonneg h, mul_comm]⟩
  · exact ⟨-b, by rw [abs_neg, abs_of_nonneg hb], by rw [abs_of_nonpos h]; ring⟩

end HeatShape

open HeatShape in
/-- **The local limit theorem for the walk on `ℤ`** (row K4; for (e.scal.llt), `paper/phi44eps.tex`, line 3859). -/
theorem lineHeatKernelLimit : Phi44Eps.LineHeatKernelLimit.Stmt := by
  intro a ha
  refine ⟨(2 * Real.pi)⁻¹ * (symbolConst a * quarticConst a * √(Real.pi ^ 3 / 2)), fun t ht n => ?_⟩
  have ht0 : 0 < t := by linarith
  have hpi := Real.pi_pos
  obtain ⟨τ, hτ, hn⟩ := exists_shift n (by positivity : 0 ≤ a / √t)
  have hrate : Real.exp (-(n * τ)) = Real.exp (-(a * |(n : ℝ)| / √t)) := by rw [hn]; congr 2; ring
  have hpow : t ^ (-(3 / 2 : ℝ)) = t⁻¹ * (√t)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]; norm_num
  set S : ℝ → ℂ := (Set.Ioc (-Real.pi) Real.pi).indicator (fun θ : ℝ => heatSymbol t ((θ : ℂ) + τ * I)) with hS
  have hcont : Continuous fun θ : ℝ => cexp (I * n * ((θ : ℂ) + τ * I)) * heatSymbol t ((θ : ℂ) + τ * I) :=
    (by fun_prop : Continuous fun θ : ℝ => cexp (I * n * ((θ : ℂ) + τ * I))).mul
      ((differentiable_heatSymbol t).continuous.comp (by fun_prop))
  have hSmul : (fun θ : ℝ => cexp (I * n * ((θ : ℂ) + τ * I)) * S θ) = (Set.Ioc (-Real.pi) Real.pi).indicator
      (fun θ : ℝ => cexp (I * n * ((θ : ℂ) + τ * I)) * heatSymbol t ((θ : ℂ) + τ * I)) := by
    funext θ; rw [hS, Set.indicator_mul_right]
  have hSint : Integrable fun θ : ℝ => cexp (I * n * ((θ : ℂ) + τ * I)) * S θ := by
    rw [hSmul, integrable_indicator_iff measurableSet_Ioc]
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp : 2 * (Real.pi : ℂ) * ((lineHeatKernel t n : ℝ) : ℂ) = ∫ θ : ℝ, cexp (I * n * ((θ : ℂ) + τ * I)) * S θ := by
    rw [lineHeatKernel_shift t τ n, intervalIntegral.integral_of_le (by linarith), hSmul, integral_indicator measurableSet_Ioc]
  have hle : ‖∫ θ : ℝ, (cexp (I * n * ((θ : ℂ) + τ * I)) * S θ -
      cexp (I * n * ((θ : ℂ) + τ * I)) * cexp (-((t : ℂ) * ((θ : ℂ) + τ * I) ^ 2)))‖ ≤
      ∫ θ : ℝ, Real.exp (-(n * τ)) * (symbolConst a * quarticConst a / t) * Real.exp (-(2 * t / Real.pi ^ 2 * θ ^ 2)) := by
    refine norm_integral_le_of_norm_le ((integrable_gaussian_rest ht0).const_mul _) (Filter.Eventually.of_forall fun θ => ?_)
    have n1 : ‖cexp (I * n * ((θ : ℂ) + τ * I))‖ = Real.exp (-(n * τ)) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    rw [← mul_sub, norm_mul, n1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_symbol_sub_le ha ht hτ θ) (Real.exp_pos _).le
  rw [integral_sub hSint (integrable_gaussian_shift ht0 τ n), ← hp, integral_gaussian_shift ht0, integral_const_mul,
    integral_gaussian_rest ht0, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi, hrate] at hle
  rw [hpow]
  refine le_of_mul_le_mul_left (hle.trans (le_of_eq ?_)) (by positivity : 0 < 2 * Real.pi)
  field_simp

end Phi44Eps.Proofs
