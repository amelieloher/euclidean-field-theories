module

public import Phi44Eps.Statements.Foundations.FndA.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter

/-!
# Fourier analysis on the torus

Proof of `Phi44Eps.TorusFourier.Stmt` (paper lines 761, 1083, 5453): inversion, Parseval's identity, and the diagonalisation of the kernels `F(-Δ)`, from the
orthogonality of the characters.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Phi44Eps.Proofs

open Phi44Eps.Proofs.Fourier

variable {N : ℕ} [NeZero N]

private theorem torusFourier_eq (f : TorusField N) (k : TorusSite N) :
    Phi44Eps.torusFourier f k = ∑ x, (f x : ℂ) * torusChar k (-x) := by
  simp only [Phi44Eps.torusFourier, exp_neg_momentumDot_torusRep]

private theorem conj_torusFourier (f : TorusField N) (k : TorusSite N) :
    conj (Phi44Eps.torusFourier f k) = ∑ x, (f x : ℂ) * torusChar k x := by
  rw [torusFourier_eq, map_sum]
  exact sum_congr rfl fun x _ => by rw [map_mul, conj_ofReal, conj_torusChar, neg_neg]

private theorem fourier_inversion (f : TorusField N) (x : TorusSite N) :
    (f x : ℂ) = ((N : ℂ)⁻¹) ^ 3 * ∑ k, Phi44Eps.torusFourier f k * torusChar k x := by
  classical
  have h : ∑ k, Phi44Eps.torusFourier f k * torusChar k x = (N : ℂ) ^ 3 * f x := by
    calc
      _ = ∑ y, (f y : ℂ) * ∑ k, torusChar k (x - y) := by
        simp_rw [torusFourier_eq, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun k _ => ?_
        rw [sub_eq_add_neg, torusChar_add_right]
        ring
      _ = _ := by simp [sum_torusChar, sub_eq_zero, mul_comm]
  rw [h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N), one_pow, one_mul]

/-- The polarised form of Parseval's identity. -/
private theorem fourier_pair (f g : TorusField N) :
    ∑ x, (f x : ℂ) * g x = ((N : ℂ)⁻¹) ^ 3 * ∑ k, conj (Phi44Eps.torusFourier f k) * Phi44Eps.torusFourier g k := by
  simp_rw [fourier_inversion g, conj_torusFourier, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring

private theorem fourier_kernel (F : ℝ → ℝ) (k : TorusSite N) :
    Phi44Eps.torusFourier (torusLaplaceKernel N F) k = F (lapSymbol (torusMomentum k)) := by
  classical
  have h (l x : TorusSite N) : torusChar l x * torusChar k (-x) = torusChar x (l - k) := by
    rw [← torusChar_neg_left, ← torusChar_add_left, torusChar_comm, sub_eq_add_neg]
  calc
    _ = ((N : ℂ)⁻¹) ^ 3 * ∑ l, (F (lapSymbol (torusMomentum l)) : ℂ) * ∑ x, torusChar x (l - k) := by
      simp_rw [torusFourier_eq, torusLaplaceKernel_eq_sum_char, mul_assoc, ← mul_sum, sum_mul]
      rw [sum_comm]
      simp_rw [mul_assoc, h, mul_sum]
    _ = _ := by
      simp only [sum_torusChar, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      rw [mul_comm (_ : ℂ) ((N : ℂ) ^ 3), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N), one_pow, one_mul]

private theorem fourier_convolution (K f : TorusField N) (k : TorusSite N) :
    Phi44Eps.torusFourier (fun x => ∑ y, K (x - y) * f y) k = Phi44Eps.torusFourier K k * Phi44Eps.torusFourier f k := by
  simp_rw [torusFourier_eq]
  push_cast
  rw [sum_mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight y)]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.coe_addRight, add_sub_cancel_right, neg_add, torusChar_add_right]
  ring

private theorem fourier_injective {f g : TorusField N} (h : ∀ k, Phi44Eps.torusFourier f k = Phi44Eps.torusFourier g k) : f = g := by
  funext x
  apply Complex.ofReal_injective
  rw [fourier_inversion f, fourier_inversion g]
  simp_rw [h]

/-- **Fourier analysis on the torus** (`Phi44Eps.TorusFourier.Stmt`). -/
public theorem torusFourier : Phi44Eps.TorusFourier.Stmt := by
  intro N _
  have hconv (F : ℝ → ℝ) (f : TorusField N) (k : TorusSite N) :
      Phi44Eps.torusFourier (fun x => ∑ y, torusLaplaceKernel N F (x - y) * f y) k =
        (F (lapSymbol (torusMomentum k)) : ℂ) * Phi44Eps.torusFourier f k := by
    rw [fourier_convolution, fourier_kernel]
  refine ⟨fun f x => ?_, fun f => ?_, hconv, fun F f => ?_, fun F G x => ?_, fun F x => ?_, fun F => ?_, lapSymbol_torusMomentum_eq_zero_iff⟩
  · simp_rw [exp_momentumDot_torusRep]
    exact fourier_inversion f x
  · apply Complex.ofReal_injective
    have h := fourier_pair f f
    simp_rw [Complex.conj_mul'] at h
    push_cast
    simpa only [pow_two] using h
  · apply Complex.ofReal_injective
    have h := fourier_pair f fun x => ∑ y, torusLaplaceKernel N F (x - y) * f y
    simp_rw [hconv, mul_left_comm _ ((F _ : ℝ) : ℂ), Complex.conj_mul'] at h
    push_cast at h ⊢
    rw [← h]
    simp_rw [mul_sum, mul_assoc]
  · refine congrFun (fourier_injective (f := fun x => ∑ y, torusLaplaceKernel N F (x - y) * torusLaplaceKernel N G y) fun k => ?_) x
    rw [hconv, fourier_kernel, fourier_kernel]
    push_cast
    rfl
  · apply Complex.ofReal_injective
    rw [torusLaplaceKernel_eq_sum_char, torusLaplaceKernel_eq_sum_char]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg (TorusSite N))]
    simp only [Equiv.neg_apply, lapSymbol_torusMomentum_neg, torusChar_neg_left, neg_neg]
  · apply Complex.ofReal_injective
    have h := fourier_kernel (N := N) F 0
    simp only [torusFourier_eq, torusChar_zero_left, mul_one, (lapSymbol_torusMomentum_eq_zero_iff (0 : TorusSite N)).mpr rfl] at h
    push_cast
    exact h

end Phi44Eps.Proofs
