module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The characters of the discrete torus

`torusChar k x = e^{2πi k·x/N}` for `k, x ∈ (ℤ/N)³`. It equals `e^{ip·z}` for the momentum `p = 2πk/N` and every representative `z ∈ ℤ³` of `x`
(`exp_momentumDot_torusMomentum`); the characters are orthogonal (`sum_torusChar`), and the kernel of `F(-Δ)` on the torus is their combination with the
coefficients `F(ω₀(2πk/N))` (`torusLaplaceKernel_eq_sum_char`). Paper lines 761, 5453.
-/

public section

open Finset Complex
open scoped ComplexConjugate

namespace Phi44Eps.Proofs.Fourier

variable {N : ℕ} [NeZero N]

/-- The character `e^{2πi k·x/N}` of the torus of side `N`. -/
@[expose] noncomputable def torusChar (k x : TorusSite N) : ℂ := ∏ i, ZMod.stdAddChar (k i * x i)

/-- The one-dimensional character in terms of an angle: `e^{i(2πa/N)z}` for `a ∈ {0, …, N-1}` and an integer `z`. -/
theorem stdAddChar_val_mul (a : ZMod N) (z : ℤ) :
    ZMod.stdAddChar (a * (z : ZMod N)) = exp (((2 * Real.pi * (a.val : ℝ) / N * (z : ℝ) : ℝ) : ℂ) * I) := by
  have hcast : ((((a.val : ℤ) * z : ℤ)) : ZMod N) = a * z := by simp
  rw [← hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- `e^{ip·z} = e^{2πi k·z/N}` for the momentum `p = 2πk/N` and every site `z ∈ ℤ³`. -/
theorem exp_momentumDot_torusMomentum (k : TorusSite N) (z : Site) :
    exp ((momentumDot (torusMomentum k) z : ℂ) * I) = torusChar k (torusProj N z) := by
  simp only [torusChar, torusProj, stdAddChar_val_mul, ← Complex.exp_sum]
  congr 1
  simp only [momentumDot, torusMomentum]
  push_cast
  rw [Finset.sum_mul]

/-- `e^{ip·x} = e^{2πi k·x/N}` for the representative of `x` in the cube `[-N/2, N/2)³`. -/
theorem exp_momentumDot_torusRep (k x : TorusSite N) :
    exp ((momentumDot (torusMomentum k) (torusRep x) : ℂ) * I) = torusChar k x := by
  rw [exp_momentumDot_torusMomentum, torusProj_torusRep]

theorem torusChar_comm (k x : TorusSite N) : torusChar k x = torusChar x k := by
  simp only [torusChar, mul_comm]

theorem torusChar_add_right (k x y : TorusSite N) : torusChar k (x + y) = torusChar k x * torusChar k y := by
  simp only [torusChar, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, prod_mul_distrib]

theorem torusChar_add_left (k l x : TorusSite N) : torusChar (k + l) x = torusChar k x * torusChar l x := by
  simp only [torusChar, Pi.add_apply, add_mul, AddChar.map_add_eq_mul, prod_mul_distrib]

theorem torusChar_neg_left (k x : TorusSite N) : torusChar (-k) x = torusChar k (-x) := by
  simp only [torusChar, Pi.neg_apply, neg_mul, mul_neg]

@[simp] theorem torusChar_zero_left (x : TorusSite N) : torusChar 0 x = 1 := by simp [torusChar]

@[simp] theorem torusChar_zero_right (k : TorusSite N) : torusChar k 0 = 1 := by simp [torusChar]

/-- Complex conjugation reflects the site. -/
theorem conj_torusChar (k x : TorusSite N) : conj (torusChar k x) = torusChar k (-x) := by
  rw [← torusProj_torusRep x, ← exp_momentumDot_torusMomentum, ← Complex.exp_conj]
  have hneg : -torusProj N (torusRep x) = torusProj N (-torusRep x) := by
    funext i; simp [torusProj]
  rw [hneg, ← exp_momentumDot_torusMomentum]
  congr 1
  simp [momentumDot]

/-- `e^{-ip·x}` for the representative of `x` in the cube. -/
theorem exp_neg_momentumDot_torusRep (k x : TorusSite N) :
    exp (-(momentumDot (torusMomentum k) (torusRep x) : ℂ) * I) = torusChar k (-x) := by
  rw [← conj_torusChar, ← exp_momentumDot_torusRep, ← Complex.exp_conj]
  simp

/-- Orthogonality of the characters. -/
theorem sum_torusChar (x : TorusSite N) : ∑ k, torusChar k x = if x = 0 then (N : ℂ) ^ 3 else 0 := by
  classical
  have h (t : ZMod N) : ∑ j : ZMod N, ZMod.stdAddChar (j * t) = if t = 0 then (N : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht, ZMod.card]
    · simp_rw [mul_comm _ t]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)
  change (∑ j : Fin 3 → ZMod N, ∏ c, ZMod.stdAddChar (j c * x c)) = _
  rw [← Fintype.piFinset_univ, sum_prod_piFinset univ (fun (c : Fin 3) (j : ZMod N) => ZMod.stdAddChar (j * x c))]
  simp_rw [h]
  split_ifs with ha
  · simp [ha]
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp ha
    exact prod_eq_zero (mem_univ c) (ite_eq_right hc)

/-- `cos p_i` at the momentum `p = 2πk/N` is the real part of the character of `ℤ/N` at `k_i`. -/
theorem cos_torusMomentum (k : TorusSite N) (i : Fin 3) :
    Real.cos (torusMomentum k i) = (ZMod.stdAddChar (k i)).re := by
  have h := stdAddChar_val_mul (k i) 1
  rw [Int.cast_one, mul_one] at h
  rw [h, Complex.exp_ofReal_mul_I_re]
  simp [torusMomentum]

/-- The symbol of the Laplacian is even on the momenta of the torus. -/
theorem lapSymbol_torusMomentum_neg (k : TorusSite N) :
    lapSymbol (torusMomentum (-k)) = lapSymbol (torusMomentum k) := by
  have h (t : ZMod N) : (ZMod.stdAddChar (-t)).re = (ZMod.stdAddChar t).re := by
    rw [AddChar.map_neg_eq_conj, Complex.conj_re]
  simp only [lapSymbol, cos_torusMomentum, Pi.neg_apply, h]

/-- The symbol of the Laplacian vanishes at the momentum `0` only. -/
theorem lapSymbol_torusMomentum_eq_zero_iff (k : TorusSite N) : lapSymbol (torusMomentum k) = 0 ↔ k = 0 := by
  constructor
  · intro h
    have h' : ∑ i, (1 - Real.cos (torusMomentum k i)) = 0 := by simpa [lapSymbol] using h
    rw [sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _)] at h'
    funext i
    have hi := h' i (mem_univ i)
    have hre : (ZMod.stdAddChar (k i)).re = 1 := by rw [← cos_torusMomentum]; linarith
    have hone : ZMod.stdAddChar (k i) = 1 := by
      have hn : ‖ZMod.stdAddChar (k i)‖ = 1 := AddChar.norm_apply _ _
      rw [Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.mp (hre.trans hn.symm)), hn, Complex.ofReal_one]
    exact ZMod.injective_stdAddChar (by rw [hone]; simp)
  · rintro rfl
    simp [lapSymbol, torusMomentum]

/-- The kernel of `F(-Δ)` on the torus is `N⁻³ ∑ₖ F(ω₀(2πk/N)) e^{2πi k·x/N}`: the imaginary part of the sum vanishes, since the symbol is even. -/
theorem torusLaplaceKernel_eq_sum_char (F : ℝ → ℝ) (x : TorusSite N) :
    (torusLaplaceKernel N F x : ℂ) = ((N : ℂ)⁻¹) ^ 3 * ∑ k, (F (lapSymbol (torusMomentum k)) : ℂ) * torusChar k x := by
  have hcos (k : TorusSite N) : ((Real.cos (momentumDot (torusMomentum k) (torusRep x)) : ℝ) : ℂ) =
      (torusChar k x + torusChar (-k) x) / 2 := by
    rw [torusChar_neg_left, ← exp_neg_momentumDot_torusRep, ← exp_momentumDot_torusRep, Complex.ofReal_cos, Complex.cos]
  have hneg : ∑ k, (F (lapSymbol (torusMomentum k)) : ℂ) * torusChar (-k) x =
      ∑ k, (F (lapSymbol (torusMomentum k)) : ℂ) * torusChar k x := by
    rw [← Equiv.sum_comp (Equiv.neg (TorusSite N)) fun k => (F (lapSymbol (torusMomentum k)) : ℂ) * torusChar (-k) x]
    simp only [Equiv.neg_apply, neg_neg, lapSymbol_torusMomentum_neg]
  rw [torusLaplaceKernel]
  push_cast [hcos]
  congr 1
  simp_rw [← mul_div_assoc, mul_add]
  rw [← sum_div, sum_add_distrib, hneg]
  ring

end Phi44Eps.Proofs.Fourier
