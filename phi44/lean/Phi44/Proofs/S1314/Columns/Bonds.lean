module

public import Phi44.Defs.S1314.Corrector
import Mathlib.Tactic.Ring

/-!
# Bond expansion for the corrector estimate

The spatial multiplier identity used at paper lines 5156 and 5166.
-/

noncomputable section

open scoped ComplexConjugate Matrix

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L]

private theorem sum_translate (f : TorusSite L → ℂ) (a : TorusSite L) :
    ∑ x, f (x + a) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

private theorem hessian_action (mass g : ℝ) (φ : TorusField L)
    (v : TorusSite L → ℂ) (x : TorusSite L) :
    ∑ y, (gibbsHessian L mass g φ x y : ℂ) * v y =
      (mass + 3 * g * φ x ^ 2 : ℝ) * v x +
        ∑ k : Fin 4, (2 * v x - v (x + unitSite k) - v (x - unitSite k)) := by
  classical
  simp only [gibbsHessian, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply,
    laplacian, Matrix.of_apply, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sub,
    Complex.ofReal_sum, add_mul, sub_mul, neg_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_ofNat, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The diagonal potential and the oriented positive-coordinate bond expansion
of the matrix term. -/
public theorem hessian_bond_form (mass g : ℝ) (φ : TorusField L)
    (v w : TorusSite L → ℂ) :
    (∑ x, ∑ y, conj (v x) * (gibbsHessian L mass g φ x y : ℂ) * w y) =
      (∑ x, conj (v x) * (mass + 3 * g * φ x ^ 2 : ℝ) * w x) +
        ∑ x, ∑ k : Fin 4, conj (v (x + unitSite k) - v x) * (w (x + unitSite k) - w x) := by
  classical
  calc
    _ = ∑ x, conj (v x) * ((mass + 3 * g * φ x ^ 2 : ℝ) * w x +
        ∑ k : Fin 4, (2 * w x - w (x + unitSite k) - w (x - unitSite k))) := by
      apply Finset.sum_congr rfl
      intro x _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hessian_action]
      simp only [mul_assoc]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      congr 1
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (TorusSite L)))]
      apply Finset.sum_congr rfl
      intro k _
      let a : TorusSite L := unitSite k
      have ha := sum_translate (fun x => conj (v x) * w x) a
      have hb := sum_translate (fun x => conj (v x) * w (x - a)) a
      simp only [add_sub_cancel_right] at hb
      change (∑ x, conj (v x) * (2 * w x - w (x + a) - w (x - a))) =
        ∑ x, conj (v (x + a) - v x) * (w (x + a) - w x)
      simp only [map_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
      have h₂ (x : TorusSite L) : conj (v x) * (2 * w x) = 2 * (conj (v x) * w x) := by
        ring
      simp_rw [h₂]
      rw [← Finset.mul_sum, ha, hb]
      ring

private theorem bond_weight (a b : ℝ) (u v : ℂ) :
    (conj ((b : ℂ) * v - (a : ℂ) * u) * ((b : ℂ) * v - (a : ℂ) * u)).re -
      (conj ((b ^ 2 : ℝ) * v - (a ^ 2 : ℝ) * u) * (v - u)).re =
      (b - a) ^ 2 * (conj u * v).re := by
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Site multiplication localizes the Hessian with one correction per bond.
The real part allows the field to be complex. -/
public theorem hessian_weight_re (mass g : ℝ) (φ : TorusField L)
    (w : TorusSite L → ℝ) (v : TorusSite L → ℂ) :
    (∑ x, ∑ y, conj ((w x : ℂ) * v x) * (gibbsHessian L mass g φ x y : ℂ) *
      ((w y : ℂ) * v y)).re -
    (∑ x, ∑ y, conj (((w x ^ 2 : ℝ) : ℂ) * v x) *
      (gibbsHessian L mass g φ x y : ℂ) * v y).re =
    ∑ x, ∑ k : Fin 4, (w (x + unitSite k) - w x) ^ 2 *
      (conj (v x) * v (x + unitSite k)).re := by
  rw [hessian_bond_form, hessian_bond_form]
  simp only [Complex.add_re, Complex.re_sum]
  have hd (x : TorusSite L) :
      conj ((w x : ℂ) * v x) * (mass + 3 * g * φ x ^ 2 : ℝ) * ((w x : ℂ) * v x) =
        conj (((w x ^ 2 : ℝ) : ℂ) * v x) * (mass + 3 * g * φ x ^ 2 : ℝ) * v x := by
    simp only [map_mul, Complex.ofReal_pow, map_pow, Complex.conj_ofReal]
    ring
  simp_rw [hd]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => bond_weight (w x) (w (x + unitSite k)) (v x) (v (x + unitSite k))

end Phi44.Proofs.Columns
