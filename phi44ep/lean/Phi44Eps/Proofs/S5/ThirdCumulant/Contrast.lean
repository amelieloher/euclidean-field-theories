module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The third cumulant as a mean over four copies

For the proof of the inequality of Griffiths, Hurst and Sherman (paper `paper/phi44eps.tex`, line 960). On a finite set with weights `w` the sum over four independent copies of the
product of the contrasts `F₀(a)+F₀(b)-F₀(c)-F₀(d)`, `F₁(a)-F₁(b)+F₁(c)-F₁(d)` and `-F₂(a)+F₂(b)+F₂(c)-F₂(d)` is `-4` times the unnormalised third cumulant.
-/

public section

open Finset

namespace Phi44Eps.Proofs.ThirdCumulant

variable {S : Type*} [Fintype S]

/-- The coefficients of the four coordinates `α, β, γ, δ`. -/
@[expose] def contrast (j i : Fin 4) : ℝ :=
  (![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![-1, 1, 1, -1]] : Fin 4 → Fin 4 → ℝ) j i

/-- The factor of the copy `i` in `F₀(z a) F₁(z b) F₂(z c)`: the flags say whether the copy is `a`, `b`, `c`. -/
private def factor (F : Fin 3 → S → ℝ) (x y u : Bool) (s : S) : ℝ := (if x then F 0 s else 1) * (if y then F 1 s else 1) * if u then F 2 s else 1

omit [Fintype S] in
private theorem prod_factor (F : Fin 3 → S → ℝ) (z : Fin 4 → S) (a b c : Fin 4) :
    ∏ i, factor F (a == i) (b == i) (c == i) (z i) = F 0 (z a) * F 1 (z b) * F 2 (z c) := by
  simp only [factor, prod_mul_distrib, beq_iff_eq, prod_ite_eq, mem_univ, ite_true]

/-- The identity for the contrasts, with numbers `m x y u` in place of the moments. -/
private theorem sum_contrast_moment (m : Bool → Bool → Bool → ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, (contrast 1 a * contrast 2 b * contrast 3 c) * ∏ i, m (a == i) (b == i) (c == i) =
      -4 * m false false false * (m false false false ^ 2 * m true true true - m false false false * m true true false * m false false true -
        m false false false * m true false true * m false true false - m false false false * m false true true * m true false false +
        2 * m true false false * m false true false * m false false true) := by
  simp only [contrast, Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, beq_self_eq_true, Fin.reduceBEq]
  ring

/-- The product of the contrasts `β, γ, δ` of three functions of the four copies. -/
@[expose] def observable (F : Fin 3 → S → ℝ) (z : Fin 4 → S) : ℝ :=
  (∑ a : Fin 4, contrast 1 a * F 0 (z a)) * (∑ b : Fin 4, contrast 2 b * F 1 (z b)) * ∑ c : Fin 4, contrast 3 c * F 2 (z c)

omit [Fintype S] in
private theorem observable_expand (F : Fin 3 → S → ℝ) (z : Fin 4 → S) (v : ℝ) :
    observable F z * v = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (contrast 1 a * contrast 2 b * contrast 3 c) * ((F 0 (z a) * F 1 (z b) * F 2 (z c)) * v) := by
  rw [observable]
  rw [sum_mul]
  simp only [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-- The product of three contrasts of four copies, in terms of the moments of one copy. -/
theorem sum_contrast [DecidableEq S] (w : S → ℝ) (F : Fin 3 → S → ℝ) :
    ∑ z : Fin 4 → S, observable F z * ∏ i, w (z i) =
      -4 * (∑ s, w s) * ((∑ s, w s) ^ 2 * (∑ s, w s * (F 0 s * F 1 s * F 2 s)) - (∑ s, w s) * (∑ s, w s * (F 0 s * F 1 s)) * (∑ s, w s * F 2 s) -
        (∑ s, w s) * (∑ s, w s * (F 0 s * F 2 s)) * (∑ s, w s * F 1 s) - (∑ s, w s) * (∑ s, w s * (F 1 s * F 2 s)) * (∑ s, w s * F 0 s) +
        2 * (∑ s, w s * F 0 s) * (∑ s, w s * F 1 s) * ∑ s, w s * F 2 s) := by
  have h1 (a b c : Fin 4) : ∑ z : Fin 4 → S, (F 0 (z a) * F 1 (z b) * F 2 (z c)) * ∏ i, w (z i) =
      ∏ i, ∑ s, w s * factor F (a == i) (b == i) (c == i) s := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, prod_factor, mul_comm]
  have h2 : ∑ z : Fin 4 → S, observable F z * ∏ i, w (z i) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, (contrast 1 a * contrast 2 b * contrast 3 c) *
        ∏ i, ∑ s, w s * factor F (a == i) (b == i) (c == i) s := by
    simp only [observable_expand, ← h1, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
  rw [h2, sum_contrast_moment fun x y u => ∑ s, w s * factor F x y u s]
  simp only [factor, Bool.false_eq_true, ite_false, ite_true, mul_one, one_mul]

end Phi44Eps.Proofs.ThirdCumulant
