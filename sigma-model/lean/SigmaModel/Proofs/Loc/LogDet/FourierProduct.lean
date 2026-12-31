module

public import SigmaModel.Defs.Loc.Determinant
public import SigmaModel.Proofs.Loc.LogDet.Strip
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! The reduced Laplacian log determinant as a sum over transverse modes (L3138-L3142). -/

public section

open Finset Real

namespace SigmaModel.LocLogDetStrip

private noncomputable def root (n : ℕ) : ℂ :=
  Complex.exp (2 * π * Complex.I / n)

private theorem root_primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

private theorem root_pow (n k : ℕ) :
    root n ^ k = Complex.exp (((2 * π * k / n : ℝ) : ℂ) * Complex.I) := by
  rw [root, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem prod_sub_root {n : ℕ} (hn : 0 < n) (z : ℂ) :
    (∏ k ∈ range n, (z - root n ^ k)) = z ^ n - 1 := by
  have hp := X_pow_sub_C_eq_prod (root_primitive hn) hn (one_pow n)
  have he := congrArg (Polynomial.eval z) hp
  simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, mul_one] using he.symm

private theorem prod_strip {n : ℕ} (hn : 0 < n) (s : ℝ) :
    (∏ k ∈ range n, symbol (2 * π * k / n) (2 * π * s)) =
      exp (n * rate s) * (1 - exp (-(n * rate s))) ^ 2 := by
  simp_rw [symbol_factor, ← root_pow, norm_sub_rev (a := _)]
  rw [prod_mul_distrib, prod_const, card_range, prod_pow, ← norm_prod, prod_sub_root hn]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← exp_nat_mul, mul_neg]
  ring

private theorem prod_strip_zero {n : ℕ} (hn : 0 < n) :
    (∏ k ∈ range (n - 1), symbol (2 * π * (↑k + 1) / n) 0) = (n : ℝ) ^ 2 := by
  have hn' : n - 1 + 1 = n := by omega
  have hp := (show IsPrimitiveRoot (root n) (n - 1 + 1) by
    rw [hn']; exact root_primitive hn).prod_one_sub_pow_eq_order
  have h (k : ℕ) : symbol (2 * π * (↑k + 1) / n) 0 = ‖1 - root n ^ (k + 1)‖ ^ 2 := by
    have h := symbol_factor (2 * π * ((k + 1 : ℕ) : ℝ) / n) 0
    rw [← root_pow] at h
    simpa only [Nat.cast_add, Nat.cast_one, rate_zero, mul_zero, exp_zero, neg_zero,
      Complex.ofReal_one, one_mul, norm_sub_rev] using h
  simp_rw [h]
  rw [prod_pow, ← norm_prod, hp, show ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) by exact_mod_cast hn',
    Complex.norm_natCast]

private theorem log_prod_strip {n : ℕ} (hn : 0 < n) {s : ℝ} (h₀ : 0 < s) (h₁ : s < 1) :
    (∑ k ∈ range n, log (symbol (2 * π * k / n) (2 * π * s))) =
      n * rate s + 2 * correction (n * rate s) := by
  have he : 0 < (n : ℝ) * rate s := mul_pos (by exact_mod_cast hn) (rate_pos h₀ h₁)
  have hp : 0 < 1 - exp (-(n * rate s)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos he))
  have hall : ∀ k ∈ range n, symbol (2 * π * k / n) (2 * π * s) ≠ 0 := by
    apply (Finset.prod_ne_zero_iff.mp _)
    rw [prod_strip hn s]
    positivity
  rw [← log_prod hall, prod_strip hn s, log_mul (exp_ne_zero _) (pow_ne_zero _ hp.ne'),
    log_exp, log_pow, correction]
  norm_num

private theorem log_prod_strip_zero {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ range (n - 1), log (symbol (2 * π * (↑k + 1) / n) 0)) = 2 * log n := by
  have hall : ∀ k ∈ range (n - 1), symbol (2 * π * (↑k + 1) / n) 0 ≠ 0 := by
    apply (Finset.prod_ne_zero_iff.mp _)
    rw [prod_strip_zero hn]
    positivity
  rw [← log_prod hall, prod_strip_zero hn, log_pow]
  norm_num

private theorem cos_centered {n : ℕ} [NeZero n] (z : ZMod n) :
    cos (2 * π * (z.valMinAbs : ℝ) / n) = cos (2 * π * (z.val : ℝ) / n) := by
  rw [ZMod.valMinAbs_def_pos]
  split_ifs
  · exact_mod_cast rfl
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    push_cast
    rw [show 2 * π * ((z.val : ℝ) - n) / n = 2 * π * z.val / n - 2 * π by field_simp,
      cos_sub_two_pi]

private theorem sum_zmod {n : ℕ} [NeZero n] (f : ℕ → ℝ) :
    (∑ z : ZMod n, f z.val) = ∑ j ∈ range n, f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (ZMod.finEquiv n).toEquiv
  intro j
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private theorem reducedLog_grid (t w : ℕ) [NeZero t] [NeZero w] :
    locReducedLog laplaceForm t w =
      ∑ j ∈ range w, ∑ k ∈ range t, log (symbol (2 * π * k / t) (2 * π * j / w)) := by
  let f (z : Site t w) := log (formSymbol laplaceForm (Bg.torusMomentum z))
  have hf₀ : f 0 = 0 := by
    norm_num [f, symbol_eq, Bg.torusMomentum, symbol]
  have hf : ∀ z : Site t w,
      f z = log (symbol (2 * π * (z.1.val : ℝ) / t) (2 * π * (z.2.val : ℝ) / w)) := by
    intro z
    change log (formSymbol laplaceForm (Bg.torusMomentum z)) = _
    rw [symbol_eq]
    change log (symbol (2 * π * (z.1.valMinAbs : ℝ) / t)
      (2 * π * (z.2.valMinAbs : ℝ) / w)) = _
    simp only [symbol, cos_centered]
  change (∑ z ∈ (univ : Finset (Site t w)).erase 0, f z) = _
  rw [← add_zero (∑ z ∈ (univ : Finset (Site t w)).erase 0, f z), ← hf₀,
    sum_erase_add _ _ (mem_univ _)]
  simp only [hf]
  let g (k j : ℕ) := log (symbol (2 * π * k / t) (2 * π * j / w))
  change (∑ z : ZMod t × ZMod w, g z.1.val z.2.val) =
    ∑ j ∈ range w, ∑ k ∈ range t, g k j
  rw [Fintype.sum_prod_type_right' (fun (k : ZMod t) (j : ZMod w) => g k.val j.val)]
  have he (j : ZMod w) := sum_zmod (n := t) (fun k => g k j.val)
  simp_rw [he]
  exact sum_zmod (n := w) (fun j => ∑ k ∈ range t, g k j)

theorem reducedLog_eq (t w : ℕ) [NeZero t] [NeZero w] :
    locReducedLog laplaceForm t w =
      2 * log t + (t : ℝ) * (∑ j ∈ range (w - 1), rate ((↑j + 1) / w)) +
        2 * ∑ j ∈ range (w - 1), correction ((t : ℝ) * rate ((↑j + 1) / w)) := by
  have ht : 0 < t := NeZero.pos t
  have hw : 0 < w := NeZero.pos w
  have hw' : w - 1 + 1 = w := by omega
  have ht' : t - 1 + 1 = t := by omega
  have hzero :
      (∑ k ∈ range t, log (symbol (2 * π * k / t) (2 * π * (0 : ℕ) / w))) = 2 * log t := by
    conv_lhs => rw [← ht', sum_range_succ']
    -- Restore the period in the integrand after splitting the index range.
    simp only [ht', Nat.cast_zero, mul_zero, zero_div, Nat.cast_add, Nat.cast_one]
    have hz : log (symbol 0 0) = 0 := by norm_num [symbol]
    rw [hz, add_zero]
    exact log_prod_strip_zero ht
  have hpos (j : ℕ) (hj : j ∈ range (w - 1)) :
      (∑ k ∈ range t, log (symbol (2 * π * k / t) (2 * π * (j + 1 : ℕ) / w))) =
        (t : ℝ) * rate ((↑j + 1) / w) + 2 * correction ((t : ℝ) * rate ((↑j + 1) / w)) := by
    have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
    have h₀ : 0 < ((j : ℝ) + 1) / w := by positivity
    have h₁ : ((j : ℝ) + 1) / w < 1 := (div_lt_one hwR).2 (by
      exact_mod_cast (show j + 1 < w by have := mem_range.mp hj; omega))
    simpa only [Nat.cast_add, Nat.cast_one, mul_div_assoc] using log_prod_strip ht h₀ h₁
  rw [reducedLog_grid, ← hw', sum_range_succ']
  simp only [hw']
  rw [hzero, sum_congr rfl hpos, sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

end SigmaModel.LocLogDetStrip