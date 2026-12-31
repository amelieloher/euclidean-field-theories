module

public import SigmaModel.Statements.Bg.Lattice.Trapezoid
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Fourth-order trapezoid remainder

`Trapezoid.Stmt` gives the endpoint correction used at L3142–L3145.
-/

public section

namespace SigmaModel.Bg

open MeasureTheory Set
open scoped Interval

private theorem cellRemainder {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b B : ℝ} (hab : a ≤ b)
    (hb : ∀ x ∈ Icc a b, |iteratedDeriv 4 f x| ≤ B) :
    |trapezoidal_error f 1 a b - (b - a) ^ 2 / 12 * (deriv f b - deriv f a)| ≤
      B * (b - a) ^ 5 / 24 := by
  let K (x : ℝ) := -(x - a) ^ 2 * (b - x) ^ 2 / 24
  let K₁ (x : ℝ) := -((x - a) * (b - x) ^ 2 - (x - a) ^ 2 * (b - x)) / 12
  let K₂ (x : ℝ) := (x - a) * (b - x) / 2 - (b - a) ^ 2 / 12
  let K₃ (x : ℝ) := (b - x - (x - a)) / 2
  let F (x : ℝ) := K x * iteratedDeriv 3 f x - K₁ x * iteratedDeriv 2 f x +
    K₂ x * deriv f x - K₃ x * f x
  have hK (x : ℝ) : HasDerivAt K (K₁ x) x := by
    dsimp only [K, K₁]
    convert (((hasDerivAt_id x).sub_const a).pow 2).neg.mul
      (((hasDerivAt_id x).const_sub b).pow 2) |>.div_const 24 using 1 <;>
      first | (funext y; simp) | (norm_num; ring)
  have hK₁ (x : ℝ) : HasDerivAt K₁ (K₂ x) x := by
    dsimp only [K₁, K₂]
    let hu := (hasDerivAt_id x).sub_const a
    let hv := (hasDerivAt_id x).const_sub b
    convert ((hu.mul (hv.pow 2)).sub ((hu.pow 2).mul hv)).neg.div_const 12 using 1 <;>
      first | (funext y; simp) | (norm_num; ring)
  have hK₂ (x : ℝ) : HasDerivAt K₂ (K₃ x) x := by
    dsimp only [K₂, K₃]
    convert ((((hasDerivAt_id x).sub_const a).mul
      ((hasDerivAt_id x).const_sub b)).div_const 2).sub_const ((b - a) ^ 2 / 12)
        using 1 <;>
      first | (funext y; simp) | (norm_num; ring)
  have hK₃ (x : ℝ) : HasDerivAt K₃ (-1) x := by
    dsimp only [K₃]
    convert (((hasDerivAt_id x).const_sub b).sub
      ((hasDerivAt_id x).sub_const a)).div_const 2 using 1 <;>
      first | (funext y; simp) | norm_num
  have hd (j : ℕ) (hj : j < 4) (x : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt
  have hF (x : ℝ) : HasDerivAt F (K x * iteratedDeriv 4 f x + f x) x := by
    have hd₁ : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      simpa only [iteratedDeriv_one] using hd 1 (by decide) x
    have h₀ : HasDerivAt f (deriv f x) x :=
      (hf.differentiable (by norm_num) x).hasDerivAt
    convert ((((hK x).mul (hd 3 (by decide) x)).sub
      ((hK₁ x).mul (hd 2 (by decide) x))).add ((hK₂ x).mul hd₁)).sub
      ((hK₃ x).mul h₀) using 1
    ring
  have hc : Continuous (fun x => K x * iteratedDeriv 4 f x) := by
    apply Continuous.mul _ (hf.continuous_iteratedDeriv 4 (by norm_num))
    dsimp only [K]
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) ((hc.add hf.continuous).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable a b)
    (hf.continuous.intervalIntegrable a b)] at he
  have hidentity :
      trapezoidal_error f 1 a b - (b - a) ^ 2 / 12 * (deriv f b - deriv f a) =
        ∫ x in a..b, K x * iteratedDeriv 4 f x := by
    unfold trapezoidal_error
    rw [trapezoidal_integral_one]
    simp [F, K, K₁, K₂, K₃] at he ⊢
    linear_combination -he
  rw [hidentity, ← Real.norm_eq_abs]
  calc
    _ ≤ (B * (b - a) ^ 4 / 24) * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      have hx' : x ∈ Icc a b := uIcc_of_le hab ▸ uIoc_subset_uIcc hx
      have hu : |x - a| ≤ b - a := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx'.1)]
        linarith [hx'.2]
      have hv : |b - x| ≤ b - a := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx'.2)]
        linarith [hx'.1]
      simp only [K, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_pow,
        show |(24 : ℝ)| = 24 by norm_num]
      calc
        _ ≤ ((b - a) ^ 2 * (b - a) ^ 2 / 24) * B := by
          gcongr
          exact hb x hx'
        _ = _ := by ring
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

theorem Trapezoid.proof : Trapezoid.Stmt := by
  refine ⟨1 / 24, by norm_num, ?_⟩
  intro f hf B _ hb N hN
  let h : ℝ := (N : ℝ)⁻¹
  let a (i : ℕ) : ℝ := (i : ℝ) * h
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hh : 0 ≤ h := by positivity
  have ha₀ : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, h, hn]
  have hstep (i : ℕ) : a (i + 1) - a i = h := by simp [a, add_mul]
  let E (i : ℕ) := trapezoidal_error f 1 (a i) (a (i + 1)) -
    h ^ 2 / 12 * (deriv f (a (i + 1)) - deriv f (a i))
  have hcell (i : ℕ) (hi : i ∈ Finset.range N) : |E i| ≤ B * h ^ 5 / 24 := by
    have hle : a i ≤ a (i + 1) := by linarith [hstep i]
    have hbound : a (i + 1) ≤ 1 := by
      rw [← haN]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hi) hh
    have h₀ : 0 ≤ a i := by positivity
    simpa only [E, hstep] using cellRemainder hf hle
      (fun x hx => hb x ⟨h₀.trans hx.1, hx.2.trans hbound⟩)
  have hsum :
      (∑ i ∈ Finset.range N, E i) =
        trapezoidal_error f N 0 1 - h ^ 2 / 12 * (deriv f 1 - deriv f 0) := by
    have he := sum_trapezoidal_error_adjacent_intervals (a := 0) (h := h) hN
      (hf.continuous.intervalIntegrable 0 (0 + (N : ℝ) * h))
    simp only [zero_add] at he
    rw [show (N : ℝ) * h = 1 from haN] at he
    simp only [E]
    have ht := Finset.sum_range_sub (fun i => deriv f (a i)) N
    change (∑ i ∈ Finset.range N, (deriv f (a (i + 1)) - deriv f (a i))) =
      deriv f (a N) - deriv f (a 0) at ht
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ht, haN, ha₀]
    simpa only [a, Nat.cast_add, Nat.cast_one] using
      congrArg (· - h ^ 2 / 12 * (deriv f 1 - deriv f 0)) he
  have hc : h ^ 2 / 12 = (1 : ℝ) / (12 * (N : ℝ) ^ 2) := by
    dsimp only [h]
    field_simp
  have htotal : (N : ℝ) * (B * h ^ 5 / 24) = (1 / 24 : ℝ) * B / (N : ℝ) ^ 4 := by
    dsimp only [h]
    field_simp
  rw [show (deriv f 1 - deriv f 0) / (12 * (N : ℝ) ^ 2) =
      h ^ 2 / 12 * (deriv f 1 - deriv f 0) by rw [hc]; ring]
  change |trapezoidal_error f N 0 1 - h ^ 2 / 12 * (deriv f 1 - deriv f 0)| ≤ _
  rw [← hsum, ← htotal]
  calc
    _ ≤ ∑ i ∈ Finset.range N, |E i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum hcell

end SigmaModel.Bg


