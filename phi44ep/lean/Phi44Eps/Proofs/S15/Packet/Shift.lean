module

public import Phi44Eps.Statements.Foundations.FndA.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter

/-!
# The quadratic form of a kernel at slowly varying functions

Paper `paper/phi44eps.tex`, lines 5953–5956. Let `G ≥ 0` be a function on the torus, and let the Fourier transform of `v` be supported in `{|p| ≤ a}`. Then `|v(· + z) - v|² ≤ a² |z|² |v|²`, and with
`⟨v, v(· + z)⟩ = |v|² - ½ |v(· + z) - v|²`
`(∑ G - ½ a² ∑ |z|² G(z)) |v|² ≤ ∑_{x,y} v(x) G(y-x) v(y) ≤ ∑ G |v|²`.
This is the bound `1 - cos u ≤ ½ u²` of the paper, without the Fourier transform of `G`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.PacketVariance

open Phi44Eps.Proofs.Fourier

variable {N : ℕ} [NeZero N]

/-- The momentum `2πk/N` in the cube `[-π,π]³`. -/
@[expose] noncomputable def cubeMomentum (k : TorusSite N) : Space := (2 * Real.pi / (N : ℝ)) • siteToSpace (torusRep k)

private theorem torusChar_eq_exp (k z : TorusSite N) : torusChar k z = Complex.exp (Complex.I * (momentumDot (cubeMomentum k) (torusRep z) : ℝ)) := by
  have h (i : Fin 3) : ZMod.stdAddChar (k i * z i) = Complex.exp (Complex.I * ((cubeMomentum k i * (torusRep z i : ℝ) : ℝ) : ℂ)) := by
    have h1 : ((torusRep k i * torusRep z i : ℤ) : ZMod N) = k i * z i := by
      have a1 := congrFun (torusProj_torusRep k) i
      have a2 := congrFun (torusProj_torusRep z) i
      simp only [torusProj] at a1 a2
      rw [Int.cast_mul, a1, a2]
    rw [← h1, ZMod.stdAddChar_coe]
    congr 1
    simp only [cubeMomentum, siteToSpace, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [torusChar, Finset.prod_congr rfl fun i _ => h i, ← Complex.exp_sum, momentumDot]
  congr 1
  push_cast
  rw [Finset.mul_sum]

private theorem norm_torusChar_sub_one_le (k z : TorusSite N) : ‖torusChar k z - 1‖ ≤ ‖cubeMomentum k‖ * torusNorm z := by
  rw [torusChar_eq_exp]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  have h : momentumDot (cubeMomentum k) (torusRep z) = inner ℝ (cubeMomentum k) (siteToSpace (torusRep z)) := by
    simp only [momentumDot, PiLp.inner_apply, siteToSpace, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h]
  exact norm_inner_le_norm _ _

private theorem torusFourier_shift (v : TorusField N) (z k : TorusSite N) :
    Phi44Eps.torusFourier (fun x => v (x + z) - v x) k = (torusChar k z - 1) * Phi44Eps.torusFourier v k := by
  have h : ∑ x, (v (x + z) : ℂ) * torusChar k (-x) = torusChar k z * ∑ x, (v x : ℂ) * torusChar k (-x) := by
    rw [← Equiv.sum_comp (Equiv.addRight z) fun x => (v x : ℂ) * torusChar k (-x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : -x = z + -(x + z) := by abel
    rw [Equiv.coe_addRight, h1, torusChar_add_right]
    ring
  simp only [Phi44Eps.torusFourier, exp_neg_momentumDot_torusRep, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h, one_mul]

/-- `|v(· + z) - v|² ≤ a² |z|² |v|²` if the Fourier transform of `v` is supported in `{|p| ≤ a}`. -/
theorem sum_sq_shift_le {v : TorusField N} {a : ℝ} (hv : ∀ k : TorusSite N, Phi44Eps.torusFourier v k ≠ 0 → ‖cubeMomentum k‖ ≤ a) (z : TorusSite N) :
    ∑ x, (v (x + z) - v x) ^ 2 ≤ a ^ 2 * torusNorm z ^ 2 * ∑ x, v x ^ 2 := by
  have hP := (torusFourier N).2.1
  rw [hP fun x => v (x + z) - v x, hP v, mul_left_comm, Finset.mul_sum _ _ (a ^ 2 * torusNorm z ^ 2)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  rw [torusFourier_shift, norm_mul, mul_pow]
  rcases eq_or_ne (Phi44Eps.torusFourier v k) 0 with h | h
  · simp [h]
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_torusChar_sub_one_le k z).trans (mul_le_mul_of_nonneg_right (hv k h) (norm_nonneg _))) 2

private theorem form_eq (G v : TorusField N) :
    ∑ x, ∑ y, v x * G (y - x) * v y = ∑ z, G z * (∑ x, v x ^ 2 - 1 / 2 * ∑ x, (v (x + z) - v x) ^ 2) := by
  have h1 (x : TorusSite N) : ∑ y, v x * G (y - x) * v y = ∑ z, v x * G z * v (x + z) := by
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    exact Finset.sum_congr rfl fun z _ => by rw [Equiv.coe_addLeft, add_sub_cancel_left]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h2 : ∑ x, v (x + z) ^ 2 = ∑ x, v x ^ 2 := Equiv.sum_comp (Equiv.addRight z) fun x => v x ^ 2
  have h3 : ∑ x, (v (x + z) - v x) ^ 2 = ∑ x, v (x + z) ^ 2 + ∑ x, v x ^ 2 - 2 * ∑ x, v x * v (x + z) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h3, h2, show ∑ x, v x ^ 2 - 1 / 2 * (∑ x, v x ^ 2 + ∑ x, v x ^ 2 - 2 * ∑ x, v x * v (x + z)) = ∑ x, v x * v (x + z) by ring, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `∑_{x,y} v(x) G(y-x) v(y) ≤ ∑ G |v|²` for `G ≥ 0`. -/
theorem form_le {G : TorusField N} (hG : ∀ z, 0 ≤ G z) (v : TorusField N) : ∑ x, ∑ y, v x * G (y - x) * v y ≤ (∑ z, G z) * ∑ x, v x ^ 2 := by
  rw [form_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hG z)
  have h : 0 ≤ ∑ x, (v (x + z) - v x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  linarith

/-- The lower bound for the form at a function whose Fourier transform is supported in `{|p| ≤ a}`. -/
theorem le_form {G v : TorusField N} (hG : ∀ z, 0 ≤ G z) {a : ℝ} (hv : ∀ k : TorusSite N, Phi44Eps.torusFourier v k ≠ 0 → ‖cubeMomentum k‖ ≤ a) :
    (∑ z, G z - a ^ 2 / 2 * ∑ z, torusNorm z ^ 2 * G z) * ∑ x, v x ^ 2 ≤ ∑ x, ∑ y, v x * G (y - x) * v y := by
  rw [form_eq, Finset.mul_sum univ _ (a ^ 2 / 2), ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  have h := mul_le_mul_of_nonneg_left (sum_sq_shift_le hv z) (hG z)
  linarith

end Phi44Eps.Proofs.PacketVariance
