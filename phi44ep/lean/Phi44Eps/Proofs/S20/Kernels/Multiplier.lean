module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Difference
import Phi44Eps.Proofs.S20.Kernels.Heat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Multipliers with compact support on the torus

`wsum_multiplier_le`: if `S` is smooth, vanishes on `[2,∞)`, and its derivatives up to an order that depends on `M` are at most `A` on `[0,2]`, then for `1 ≤ r ≤ N` the kernel of `S(-r²Δ)` on the
torus of side `N` has `∑ₓ |K(x)| (1+|x|/r)^M ≤ C_M A`. This is the standard bound for multipliers of `paper/phi44eps.tex`, line 8840, in the form of weighted sums.

The proof uses finite sums only. The multiplication of the kernel by `2 - 2 cos(2πx_j/N) ≥ 16 x_j²/N²` is the second difference of the symbol in `k_j`. Parseval's identity turns this into a weighted
`ℓ²` bound. The number of momenta with `r² ω₀ ≤ 2` is bounded by the value of the heat kernel at the origin.
-/

public section

open Finset
open scoped ContDiff ComplexConjugate

namespace Phi44Eps.Proofs.LowerKernel

variable {N : ℕ} [NeZero N]

/-! ### Differences in the momentum -/

/-- The second difference in the `j`-th momentum. -/
private def momDiff (j : Fin 3) (a : TorusField N) : TorusField N := fun k => 2 * a k - a (k + Pi.single j 1) - a (k - Pi.single j 1)

/-- The real function with the Fourier coefficients `a`, if it is real. -/
private noncomputable def synth (a : TorusField N) (x : TorusSite N) : ℂ := ((N : ℂ)⁻¹) ^ 3 * ∑ k, (a k : ℂ) * Fourier.torusChar k x

private theorem char_single (j : Fin 3) (x : TorusSite N) : Fourier.torusChar (Pi.single j 1) x = ZMod.stdAddChar (x j) := by
  rw [Fourier.torusChar, Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

private theorem synth_momDiff (j : Fin 3) (a : TorusField N) (x : TorusSite N) :
    synth (momDiff j a) x = ((2 * (1 - Real.cos (torusMomentum x j)) : ℝ) : ℂ) * synth a x := by
  have h1 : ∑ k, (a (k + Pi.single j 1) : ℂ) * Fourier.torusChar k x =
      Fourier.torusChar (-Pi.single j 1) x * ∑ k, (a k : ℂ) * Fourier.torusChar k x := by
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single j 1 : TorusSite N)) fun k => Fourier.torusChar (-Pi.single j 1) x * ((a k : ℂ) * Fourier.torusChar k x)]
    refine sum_congr rfl fun k _ => ?_
    rw [Equiv.coe_addRight, mul_left_comm, ← Fourier.torusChar_add_left, neg_add_cancel_comm_assoc]
  have h2 : ∑ k, (a (k - Pi.single j 1) : ℂ) * Fourier.torusChar k x =
      Fourier.torusChar (Pi.single j 1) x * ∑ k, (a k : ℂ) * Fourier.torusChar k x := by
    rw [mul_sum, ← Equiv.sum_comp (Equiv.subRight (Pi.single j 1 : TorusSite N)) fun k => Fourier.torusChar (Pi.single j 1) x * ((a k : ℂ) * Fourier.torusChar k x)]
    refine sum_congr rfl fun k _ => ?_
    rw [Equiv.subRight_apply, mul_left_comm, ← Fourier.torusChar_add_left, add_sub_cancel]
  have h3 : Fourier.torusChar (Pi.single j 1) x + Fourier.torusChar (-Pi.single j 1) x = ((2 * Real.cos (torusMomentum x j) : ℝ) : ℂ) := by
    rw [Fourier.torusChar_neg_left, ← Fourier.conj_torusChar, Complex.add_conj, char_single, Fourier.cos_torusMomentum]
  have h4 : ∑ k, (momDiff j a k : ℂ) * Fourier.torusChar k x = 2 * ∑ k, (a k : ℂ) * Fourier.torusChar k x -
      ∑ k, (a (k + Pi.single j 1) : ℂ) * Fourier.torusChar k x - ∑ k, (a (k - Pi.single j 1) : ℂ) * Fourier.torusChar k x := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [momDiff]
    push_cast
    ring
  rw [synth, synth, h4, h1, h2]
  have h5 : ((2 * (1 - Real.cos (torusMomentum x j)) : ℝ) : ℂ) = 2 - (Fourier.torusChar (Pi.single j 1) x + Fourier.torusChar (-Pi.single j 1) x) := by
    rw [h3]
    push_cast
    ring
  rw [h5]
  ring

private theorem synth_iterate (j : Fin 3) (n : ℕ) (a : TorusField N) (x : TorusSite N) :
    synth ((momDiff j)^[n] a) x = ((2 * (1 - Real.cos (torusMomentum x j)) : ℝ) : ℂ) ^ n * synth a x := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, synth_momDiff, pow_succ]
    ring

/-- Parseval's identity. -/
private theorem sum_norm_synth (a : TorusField N) : ∑ x, ‖synth a x‖ ^ 2 = (N : ℝ)⁻¹ ^ 3 * ∑ k, a k ^ 2 := by
  apply Complex.ofReal_injective
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 (x : TorusSite N) : ((‖synth a x‖ ^ 2 : ℝ) : ℂ) =
      ((N : ℂ)⁻¹) ^ 6 * ∑ k, ∑ l, (a k : ℂ) * a l * Fourier.torusChar x (l - k) := by
    push_cast
    rw [← Complex.conj_mul', synth, map_mul, map_pow, map_inv₀, Complex.conj_natCast, map_sum, mul_mul_mul_comm, ← pow_add, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal, Fourier.conj_torusChar, ← Fourier.torusChar_neg_left, Fourier.torusChar_comm x, sub_eq_neg_add, Fourier.torusChar_add_left]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [h1]
  rw [← mul_sum, sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (TorusSite N))) (t := (univ : Finset (TorusSite N))) (f := fun x l => _ * Fourier.torusChar x (l - _)),
    ← mul_sum, Fourier.sum_torusChar, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [← sum_mul]
  push_cast
  simp_rw [← pow_two]
  field_simp

/-! ### The symbol on a line -/

private theorem cos_line (a : ZMod N) (m : ℤ) :
    (ZMod.stdAddChar (a + (m : ZMod N))).re = Real.cos (2 * Real.pi * (a.val : ℝ) / N + m * (2 * Real.pi / N)) := by
  have h1 := Fourier.stdAddChar_val_mul a 1
  have h2 : ZMod.stdAddChar (m : ZMod N) = Complex.exp (((m * (2 * Real.pi / N) : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [Int.cast_one, mul_one, Int.cast_one, mul_one] at h1
  rw [AddChar.map_add_eq_mul, h1, h2, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]

private theorem lapSymbol_line (j : Fin 3) (k : TorusSite N) (m : ℤ) : lapSymbol (torusMomentum (k + m • (Pi.single j 1 : TorusSite N))) =
    2 * (1 - Real.cos (torusMomentum k j + m * (2 * Real.pi / N))) + 2 * ∑ i ∈ univ.erase j, (1 - Real.cos (torusMomentum k i)) := by
  rw [lapSymbol, ← add_sum_erase _ _ (mem_univ j), mul_add]
  have hj : (k + m • (Pi.single j 1 : TorusSite N)) j = k j + (m : ZMod N) := by simp
  have h1 : Real.cos (torusMomentum (k + m • (Pi.single j 1 : TorusSite N)) j) = Real.cos (torusMomentum k j + m * (2 * Real.pi / N)) := by
    rw [Fourier.cos_torusMomentum, hj, cos_line]
    rfl
  have h2 : ∑ i ∈ univ.erase j, (1 - Real.cos (torusMomentum (k + m • (Pi.single j 1 : TorusSite N)) i)) =
      ∑ i ∈ univ.erase j, (1 - Real.cos (torusMomentum k i)) := by
    refine sum_congr rfl fun i hi => ?_
    have : (k + m • (Pi.single j 1 : TorusSite N)) i = k i := by simp [ne_of_mem_erase hi]
    rw [Fourier.cos_torusMomentum, this, Fourier.cos_torusMomentum]
  rw [h1, h2]

omit [NeZero N] in
private theorem iterate_line (j : Fin 3) (k : TorusSite N) (θ η : ℝ) (n : ℕ) (a : TorusField N) (h : ℝ → ℝ)
    (ha : ∀ m : ℤ, a (k + m • (Pi.single j 1 : TorusSite N)) = h (θ + m * η)) (m : ℤ) :
    (momDiff j)^[n] a (k + m • (Pi.single j 1 : TorusSite N)) = (secondDiff η)^[n] h (θ + m * η) := by
  induction n generalizing a h with
  | zero => exact ha m
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih _ _ fun m => ?_
    have h1 : k + m • (Pi.single j 1 : TorusSite N) + Pi.single j 1 = k + (m + 1) • (Pi.single j 1 : TorusSite N) := by rw [add_smul, one_smul, add_assoc]
    have h2 : k + m • (Pi.single j 1 : TorusSite N) - Pi.single j 1 = k + (m - 1) • (Pi.single j 1 : TorusSite N) := by rw [sub_smul, one_smul, add_sub_assoc]
    rw [momDiff, h1, h2, ha, ha, ha, secondDiff]
    push_cast
    rw [show θ + ((m : ℝ) + 1) * η = θ + m * η + η by ring, show θ + ((m : ℝ) - 1) * η = θ + m * η - η by ring]

omit [NeZero N] in
private theorem exists_ne_zero (j : Fin 3) (n : ℕ) (a : TorusField N) (k : TorusSite N) (h : (momDiff j)^[n] a k ≠ 0) :
    ∃ l ∈ Icc (-(n : ℤ)) n, a (k + l • (Pi.single j 1 : TorusSite N)) ≠ 0 := by
  induction n generalizing k with
  | zero => exact ⟨0, by simp, by simpa using h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', momDiff] at h
    by_cases h0 : (momDiff j)^[n] a k = 0
    · by_cases h1 : (momDiff j)^[n] a (k + Pi.single j 1) = 0
      · have h2 : (momDiff j)^[n] a (k - Pi.single j 1) ≠ 0 := fun h2 => h (by rw [h0, h1, h2]; ring)
        obtain ⟨l, hl, hl'⟩ := ih _ h2
        refine ⟨l - 1, ?_, ?_⟩
        · rw [mem_Icc] at hl ⊢
          push_cast
          omega
        · rwa [sub_smul, one_smul, ← add_sub_assoc, add_sub_right_comm]
      · obtain ⟨l, hl, hl'⟩ := ih _ h1
        refine ⟨l + 1, ?_, ?_⟩
        · rw [mem_Icc] at hl ⊢
          push_cast
          omega
        · rwa [add_smul, one_smul, ← add_assoc, add_right_comm]
    · obtain ⟨l, hl, hl'⟩ := ih _ h0
      refine ⟨l, ?_, hl'⟩
      rw [mem_Icc] at hl ⊢
      push_cast
      omega

/-! ### The weighted `ℓ²` bound -/

private theorem heat_zero (r : ℝ) : torusLaplaceKernel N (fun X => (r ^ 2 * X) ^ 0 * Real.exp (-(r ^ 2 * X))) 0 =
    (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, Real.exp (-(r ^ 2 * lapSymbol (torusMomentum k))) := by
  have h0 : torusRep (0 : TorusSite N) = 0 := by
    funext i
    simp [torusRep]
  simp [torusLaplaceKernel, h0, momentumDot]

/-- The differences of the symbol are bounded. -/
private theorem abs_momDiff_le (n : ℕ) {S : ℝ → ℝ} {r A : ℝ} (hS : ContDiff ℝ ∞ S) (h2 : ∀ u, 2 ≤ u → S u = 0) (hr : 1 ≤ r)
    (hA : ∀ i ≤ 2 * n, ∀ u ∈ Set.Icc (0 : ℝ) 2, |iteratedDeriv i S u| ≤ A) (j : Fin 3) (k : TorusSite N) :
    |(momDiff j)^[n] (fun k => S (r ^ 2 * lapSymbol (torusMomentum k))) k| ≤
      ((2 * Real.pi / N) ^ 2) ^ n * ((2 * n).factorial * A * (3 * r) ^ (2 * n)) := by
  set b : ℝ := 2 * ∑ i ∈ univ.erase j, (1 - Real.cos (torusMomentum k i)) with hbdef
  have hb : 0 ≤ b := mul_nonneg zero_le_two (sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _))
  have h := iterate_line j k (torusMomentum k j) (2 * Real.pi / N) n (fun k => S (r ^ 2 * lapSymbol (torusMomentum k)))
    (fun q => S (r ^ 2 * (2 * (1 - Real.cos q) + b))) (fun m => by simp only [lapSymbol_line, hbdef]) 0
  rw [zero_smul, add_zero] at h
  rw [h]
  refine abs_iterate_secondDiff_le (by positivity) n ?_ (fun q => abs_iteratedDeriv_symbol_le hS h2 hr hb (2 * n) hA q) _
  exact hS.comp (contDiff_const.mul ((contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).add contDiff_const))

omit [NeZero N] in
/-- The differences of the symbol vanish outside a neighbourhood of the momenta with `r² ω₀ ≤ 2`. -/
private theorem one_le_sum_exp (n : ℕ) {S : ℝ → ℝ} {r : ℝ} (h2 : ∀ u, 2 ≤ u → S u = 0) (j : Fin 3) (k : TorusSite N)
    (h0 : (momDiff j)^[n] (fun k => S (r ^ 2 * lapSymbol (torusMomentum k))) k ≠ 0) :
    1 ≤ ∑ l ∈ Icc (-(n : ℤ)) n, Real.exp 2 * Real.exp (-(r ^ 2 * lapSymbol (torusMomentum (k + l • (Pi.single j 1 : TorusSite N))))) := by
  obtain ⟨l, hl, hl'⟩ := exists_ne_zero j n _ k h0
  have h3 : r ^ 2 * lapSymbol (torusMomentum (k + l • (Pi.single j 1 : TorusSite N))) ≤ 2 := by
    by_contra! h4
    exact hl' (h2 _ h4.le)
  refine le_trans ?_ (single_le_sum (f := fun l : ℤ => Real.exp 2 * Real.exp (-(r ^ 2 * lapSymbol (torusMomentum (k + l • (Pi.single j 1 : TorusSite N))))))
    (fun i _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le) hl)
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith)

private theorem sum_shift_exp (n : ℕ) (r : ℝ) (j : Fin 3) :
    ∑ k : TorusSite N, ∑ l ∈ Icc (-(n : ℤ)) n, Real.exp 2 * Real.exp (-(r ^ 2 * lapSymbol (torusMomentum (k + l • (Pi.single j 1 : TorusSite N))))) =
      (2 * n + 1) * (Real.exp 2 * ∑ k : TorusSite N, Real.exp (-(r ^ 2 * lapSymbol (torusMomentum k)))) := by
  rw [sum_comm]
  have h (l : ℤ) : ∑ k : TorusSite N, Real.exp 2 * Real.exp (-(r ^ 2 * lapSymbol (torusMomentum (k + l • (Pi.single j 1 : TorusSite N))))) =
      Real.exp 2 * ∑ k : TorusSite N, Real.exp (-(r ^ 2 * lapSymbol (torusMomentum k))) := by
    rw [← mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (l • (Pi.single j 1 : TorusSite N))) fun k => Real.exp (-(r ^ 2 * lapSymbol (torusMomentum k)))
  rw [sum_congr rfl fun l _ => h l, sum_const, Int.card_Icc, nsmul_eq_mul]
  congr 1
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  push_cast
  ring

/-- The sum of the squares of the differences of the symbol. -/
private theorem sum_sq_momDiff_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (S : ℝ → ℝ) (r A : ℝ), ContDiff ℝ ∞ S → (∀ u, 2 ≤ u → S u = 0) →
    1 ≤ r → r ≤ N → (∀ i ≤ 2 * n, ∀ u ∈ Set.Icc (0 : ℝ) 2, |iteratedDeriv i S u| ≤ A) → ∀ j : Fin 3,
    (N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, (momDiff j)^[n] (fun k => S (r ^ 2 * lapSymbol (torusMomentum k))) k ^ 2 ≤
      C * (r / N) ^ (4 * n) * A ^ 2 * (r ^ 3)⁻¹ := by
  obtain ⟨C, hC, hheat⟩ := heatPower_le 0 0 0
  refine ⟨((2 * n).factorial * (6 * Real.pi) ^ (2 * n)) ^ 2 * ((2 * n + 1) * (Real.exp 2 * C)), by positivity, fun N _ S r A hS h2 hr hrN hA j => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hN : (0 : ℝ) < N := hr0.trans_le hrN
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((2 * Real.pi / N) ^ 2) ^ n * ((2 * n).factorial * A * (3 * r) ^ (2 * n)) := ⟨_, rfl⟩
  have hbound (k : TorusSite N) := abs_momDiff_le n hS h2 hr hA j k
  rw [← hB] at hbound
  have hpoint (k : TorusSite N) : (momDiff j)^[n] (fun k => S (r ^ 2 * lapSymbol (torusMomentum k))) k ^ 2 ≤ B ^ 2 *
      ∑ l ∈ Icc (-(n : ℤ)) n, Real.exp 2 * Real.exp (-(r ^ 2 * lapSymbol (torusMomentum (k + l • (Pi.single j 1 : TorusSite N))))) := by
    by_cases h0 : (momDiff j)^[n] (fun k => S (r ^ 2 * lapSymbol (torusMomentum k))) k = 0
    · rw [h0, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg B) (sum_nonneg fun i _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    · refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg B) (one_le_sum_exp n h2 j k h0))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound k) 2
  have hsum := sum_le_sum fun k (_ : k ∈ (univ : Finset (TorusSite N))) => hpoint k
  rw [← mul_sum, sum_shift_exp] at hsum
  have hK := hheat N r hr hrN [] rfl 0
  rw [diffs_nil, heat_zero, pow_zero, inv_one, mul_one, add_zero] at hK
  have hK' := (le_abs_self _).trans hK
  have hBe : B = (2 * n).factorial * (6 * Real.pi) ^ (2 * n) * ((r / N) ^ (2 * n) * A) := by
    rw [hB, ← pow_mul]
    calc _ = (2 * n).factorial * ((2 * Real.pi / N) ^ (2 * n) * (3 * r) ^ (2 * n)) * A := by ring
      _ = (2 * n).factorial * ((6 * Real.pi) ^ (2 * n) * (r / N) ^ (2 * n)) * A := by
          rw [← mul_pow, ← mul_pow]
          congr 3
          field_simp
          ring
      _ = _ := by ring
  have hn : (0 : ℝ) ≤ 2 * n + 1 := by positivity
  have hi : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ 3 := by positivity
  generalize ∑ k : TorusSite N, Real.exp (-(r ^ 2 * lapSymbol (torusMomentum k))) = E at hsum hK'
  refine (mul_le_mul_of_nonneg_left hsum hi).trans ?_
  calc _ = B ^ 2 * ((2 * n + 1) * (Real.exp 2 * ((N : ℝ)⁻¹ ^ 3 * E))) := by ring
    _ ≤ B ^ 2 * ((2 * n + 1) * (Real.exp 2 * (C * (r ^ 3)⁻¹))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK' (Real.exp_pos _).le) hn) (sq_nonneg B)
    _ = _ := by
        rw [hBe]
        ring

/-- The factor `2 - 2 cos(2πx_j/N)` controls the coordinate. -/
private theorem coord_le (x : TorusSite N) (j : Fin 3) : 16 * ((torusRep x j : ℝ) / N) ^ 2 ≤ 2 * (1 - Real.cos (torusMomentum x j)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h1 : Real.cos (torusMomentum x j) = Real.cos (torusRep x j * (2 * Real.pi / N)) := by
    have h := cos_line (0 : ZMod N) (torusRep x j)
    have hx : (0 : ZMod N) + ((torusRep x j : ℤ) : ZMod N) = x j := by
      rw [zero_add]
      exact congrFun (torusProj_torusRep x) j
    rw [hx, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add] at h
    rw [Fourier.cos_torusMomentum, h]
  have h2 : |(torusRep x j : ℝ) * (2 * Real.pi / N)| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / N), mul_div_assoc', div_le_iff₀ hN]
    nlinarith [two_mul_abs_torusRep_le x j, Real.pi_pos]
  have h3 := Real.cos_le_one_sub_mul_cos_sq h2
  rw [h1]
  have h4 : 2 / Real.pi ^ 2 * (torusRep x j * (2 * Real.pi / N)) ^ 2 = 8 * ((torusRep x j : ℝ) / N) ^ 2 := by
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [h4] at h3
  linarith

/-- The weighted `ℓ²` bound in one coordinate. -/
private theorem sum_coord_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (S : ℝ → ℝ) (r A : ℝ), ContDiff ℝ ∞ S → (∀ u, 2 ≤ u → S u = 0) →
    1 ≤ r → r ≤ N → (∀ i ≤ 2 * n, ∀ u ∈ Set.Icc (0 : ℝ) 2, |iteratedDeriv i S u| ≤ A) → ∀ j : Fin 3,
    ∑ x : TorusSite N, ((torusRep x j : ℝ) / r) ^ (4 * n) * torusLaplaceKernel N (fun X => S (r ^ 2 * X)) x ^ 2 ≤ C * A ^ 2 * (r ^ 3)⁻¹ := by
  obtain ⟨C, hC, h⟩ := sum_sq_momDiff_le n
  refine ⟨C, hC, fun N _ S r A hS h2 hr hrN hA j => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hN : (0 : ℝ) < N := hr0.trans_le hrN
  have h1 := h N S r A hS h2 hr hrN hA j
  rw [← sum_norm_synth] at h1
  have h3 (x : TorusSite N) : ((r / N) ^ (4 * n)) * (((torusRep x j : ℝ) / r) ^ (4 * n) * torusLaplaceKernel N (fun X => S (r ^ 2 * X)) x ^ 2) ≤
      ‖synth ((momDiff j)^[n] fun k => S (r ^ 2 * lapSymbol (torusMomentum k))) x‖ ^ 2 := by
    have h4 : synth (fun k => S (r ^ 2 * lapSymbol (torusMomentum k))) x = (torusLaplaceKernel N (fun X => S (r ^ 2 * X)) x : ℂ) :=
      (Fourier.torusLaplaceKernel_eq_sum_char (fun X => S (r ^ 2 * X)) x).symm
    have hc := coord_le x j
    have hc0 : 0 ≤ ((torusRep x j : ℝ) / N) ^ 2 := sq_nonneg _
    rw [synth_iterate, h4, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, ← mul_assoc,
      ← mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h5 : r / N * ((torusRep x j : ℝ) / r) = torusRep x j / N := by field_simp
    rw [h5, show 4 * n = 2 * (n * 2) by ring, pow_mul]
    refine pow_le_pow_left₀ hc0 (le_trans ?_ (le_abs_self _)) _
    linarith
  have h4 := (sum_le_sum fun x (_ : x ∈ univ) => h3 x).trans h1
  rw [← mul_sum] at h4
  have h5 : 0 < (r / N) ^ (4 * n) := by positivity
  refine le_of_mul_le_mul_left (h4.trans_eq ?_) h5
  ring

omit [NeZero N] in
private theorem wt_pow_le {r : ℝ} (hr : 0 < r) (n : ℕ) (x : TorusSite N) :
    wt r x ^ (4 * n) ≤ 2 ^ (4 * n) * (1 + 3 ^ (4 * n) * ∑ j, ((torusRep x j : ℝ) / r) ^ (4 * n)) := by
  have hev : Even (4 * n) := ⟨2 * n, by ring⟩
  have h0 : 0 ≤ torusNorm x / r := div_nonneg (torusNorm_nonneg x) hr.le
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |(torusRep x i : ℝ)|) Finset.univ_nonempty
  have hmax : torusNorm x ≤ 3 * |(torusRep x j : ℝ)| := by
    refine (torusNorm_le_sum x).trans ((Finset.sum_le_card_nsmul _ _ _ hj).trans_eq ?_)
    simp
  have h1 : (torusNorm x / r) ^ (4 * n) ≤ 3 ^ (4 * n) * ∑ j, ((torusRep x j : ℝ) / r) ^ (4 * n) := by
    calc (torusNorm x / r) ^ (4 * n) ≤ (3 * |(torusRep x j : ℝ) / r|) ^ (4 * n) := by
          refine pow_le_pow_left₀ h0 ?_ _
          rw [abs_div, abs_of_pos hr, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hmax hr.le
      _ = 3 ^ (4 * n) * ((torusRep x j : ℝ) / r) ^ (4 * n) := by rw [mul_pow, hev.pow_abs]
      _ ≤ _ := by
          gcongr
          exact single_le_sum (f := fun j => ((torusRep x j : ℝ) / r) ^ (4 * n)) (fun i _ => hev.pow_nonneg _) (mem_univ j)
  have h2 : wt r x ^ (4 * n) ≤ 2 ^ (4 * n) * (1 + (torusNorm x / r) ^ (4 * n)) := by
    have hm : wt r x ≤ 2 * max 1 (torusNorm x / r) := by
      unfold wt
      linarith [le_max_left 1 (torusNorm x / r), le_max_right 1 (torusNorm x / r)]
    refine (pow_le_pow_left₀ (wt_pos hr x).le hm _).trans ?_
    rw [mul_pow]
    gcongr
    rcases le_total 1 (torusNorm x / r) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (by positivity)
  exact h2.trans (by gcongr)

/-- **Multipliers with compact support** (`paper/phi44eps.tex`, line 8840), on the torus of side `N ≥ r ≥ 1`. -/
theorem wsum_multiplier_le (M : ℕ) : ∃ (n : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ) [NeZero N] (S : ℝ → ℝ) (r A : ℝ), ContDiff ℝ ∞ S → (∀ u, 2 ≤ u → S u = 0) →
    1 ≤ r → r ≤ N → (∀ i ≤ n, ∀ u ∈ Set.Icc (0 : ℝ) 2, |iteratedDeriv i S u| ≤ A) →
    wsum r M (torusLaplaceKernel N fun X => S (r ^ 2 * X)) ≤ C * A := by
  set n := M + 2 with hn
  obtain ⟨C₀, hC₀, h₀⟩ := sum_coord_le 0
  obtain ⟨C, hC, h⟩ := sum_coord_le n
  set K : ℝ := 64 * (2 ^ (4 * n) * (C₀ + 3 ^ (4 * n) * (3 * C))) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * n, √K, Real.sqrt_pos.mpr hK0, fun N _ S r A hS h2 hr hrN hA => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (Nat.zero_le _) 0 (by simp))
  set K₁ : TorusField N := torusLaplaceKernel N fun X => S (r ^ 2 * X) with hK₁
  have h1 := h₀ N S r A hS h2 hr hrN (fun i hi => hA i (hi.trans (by omega))) 0
  simp only [mul_zero, pow_zero, one_mul] at h1
  have h3 : ∑ x, (|K₁ x| * wt r x ^ (M + 3)) ^ 2 ≤ 2 ^ (4 * n) * (C₀ + 3 ^ (4 * n) * (3 * C)) * A ^ 2 * (r ^ 3)⁻¹ := by
    calc _ ≤ ∑ x, 2 ^ (4 * n) * (K₁ x ^ 2 + 3 ^ (4 * n) * ∑ j, ((torusRep x j : ℝ) / r) ^ (4 * n) * K₁ x ^ 2) := by
          refine sum_le_sum fun x _ => ?_
          rw [mul_pow, sq_abs, ← pow_mul]
          have h4 : wt r x ^ ((M + 3) * 2) ≤ wt r x ^ (4 * n) := pow_le_pow_right₀ (one_le_wt hr0 x) (by omega)
          refine (mul_le_mul_of_nonneg_left (h4.trans (wt_pow_le hr0 n x)) (sq_nonneg _)).trans (le_of_eq ?_)
          rw [← sum_mul]
          ring
      _ = 2 ^ (4 * n) * (∑ x, K₁ x ^ 2 + 3 ^ (4 * n) * ∑ j : Fin 3, ∑ x, ((torusRep x j : ℝ) / r) ^ (4 * n) * K₁ x ^ 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm]
      _ ≤ 2 ^ (4 * n) * (C₀ * A ^ 2 * (r ^ 3)⁻¹ + 3 ^ (4 * n) * ∑ _j : Fin 3, C * A ^ 2 * (r ^ 3)⁻¹) := by
          gcongr with j _
          exact h N S r A hS h2 hr hrN hA j
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have h4 := sum_mul_sq_le_sq_mul_sq univ (fun x => |K₁ x| * wt r x ^ (M + 3)) fun x : TorusSite N => (wt r x ^ 3)⁻¹
  have h5 : ∑ x, |K₁ x| * wt r x ^ (M + 3) * (wt r x ^ 3)⁻¹ = wsum r M K₁ := by
    refine sum_congr rfl fun x _ => ?_
    have := (wt_pos hr0 x).ne'
    rw [pow_add]
    field_simp
  have h6 : ∑ x : TorusSite N, (wt r x ^ 3)⁻¹ ^ 2 ≤ 64 * r ^ 3 := by
    refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) (sum_inv_wt_le hr)
    rw [inv_pow, ← pow_mul]
  rw [h5] at h4
  have h7 : wsum r M K₁ ^ 2 ≤ (√K * A) ^ 2 := by
    calc _ ≤ _ := h4
      _ ≤ 2 ^ (4 * n) * (C₀ + 3 ^ (4 * n) * (3 * C)) * A ^ 2 * (r ^ 3)⁻¹ * (64 * r ^ 3) := by gcongr
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt hK0.le, hK]
          field_simp
  exact le_of_sq_le_sq h7 (by positivity)

end Phi44Eps.Proofs.LowerKernel
