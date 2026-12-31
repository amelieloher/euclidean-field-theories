module

public import Phi44Eps.Statements.Foundations.FndA.Reflection
import Phi44Eps.Proofs.Foundations.GaussianDomination.Halves
import Phi44Eps.Proofs.Foundations.GaussianDomination.Torus
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums

/-!
# Gaussian domination on tori of even side

The target is `gaussianDomination` (background for Lemma 5.9(i) of `paper/phi44eps.tex`, line 1083; the theorem of Fröhlich, Simon and Spencer).

With `M = -A` and `Z(v) = ∫ exp(½⟨φ-v, M(φ-v)⟩ + ∑(hφ - ½λφ²)) ∏ρ(dφ(x))`, `E[e^{⟨Av,φ⟩}] = e^{⟨v,Av⟩/2} Z(v)/Z(0)`. By the reflections across the bonds `Z(v) ≤ Z(u)` for a function `u` that is constant along all bonds, hence
constant, and `Z(u) = Z(0)`, since the rows and the columns of `A` have the sum zero.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace GaussianDomination

private theorem shiftPartition_pos {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (M : Matrix X X ℝ) (lam h : ℝ) (u : X → ℝ) :
    0 < shiftPartition g b M lam h u := by
  have : NeZero (ferroRef g b X) := ⟨fun h0 => by
    have := integral_exp_ferroExponent_pos hg b (0 : Matrix X X ℝ) 0
    rw [h0, integral_zero_measure] at this
    exact lt_irrefl _ this⟩
  exact integral_exp_pos (integrable_exp_shiftExponent hg b M lam h u)

/-- A constant shift does not change the exponent, if the rows and the columns of the matrix have the sum zero. -/
private theorem shiftExponent_const {X : Type} [Fintype X] {M : Matrix X X ℝ} (hr : ∀ x, ∑ y, M x y = 0) (hc : ∀ y, ∑ x, M x y = 0) (lam h c : ℝ) (φ : X → ℝ) :
    shiftExponent M lam h (fun _ => c) φ = shiftExponent M lam h 0 φ := by
  have h1 : ∑ x, ∑ y, φ x * M x y * c = 0 := by simp only [← sum_mul, ← mul_sum, hr, mul_zero, zero_mul, sum_const_zero]
  have h2 : ∑ x, ∑ y, c * M x y * (φ y - c) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, ← mul_sum, hc, mul_zero, zero_mul, sum_const_zero]
  have h3 (x y : X) : (φ x - c) * M x y * (φ y - c) = φ x * M x y * φ y - φ x * M x y * c - c * M x y * (φ y - c) := by ring
  simp only [shiftExponent, h3, sum_sub_distrib, h1, h2, sub_zero, Pi.zero_apply]

variable {N : ℕ} [NeZero N]

private theorem row_sum {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (x : TorusSite N) : ∑ y, kineticMatrix N ε x y = 0 := by
  simp only [kineticMatrix, sum_neg_distrib]
  have h : ∑ y, torusKineticKernel N ε (x - y) = ∑ y, torusKineticKernel N ε y := Equiv.sum_comp (Equiv.subLeft x) (torusKineticKernel N ε)
  rw [h, ((kernelRowSums ε hε).2.2.2 N).1, neg_zero]

private theorem col_sum {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (y : TorusSite N) : ∑ x, kineticMatrix N ε x y = 0 := by
  rw [← row_sum hε y]
  exact sum_congr rfl fun x _ => (kineticMatrix_isSymm ε).apply _ _

/-- **`Z(v) ≤ Z(0)`.** -/
private theorem shiftPartition_le_zero {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hN : Even N) {g : ℝ≥0∞} (hg : 0 < g) (b lam h : ℝ) (v : TorusField N) :
    shiftPartition g b (kineticMatrix N ε) lam h v ≤ shiftPartition g b (kineticMatrix N ε) lam h 0 := by
  classical
  obtain ⟨u, hu, hle⟩ := exists_constant_ge (S := Bond) (Z := shiftPartition g b (kineticMatrix N ε) lam h) (shiftPartition_pos hg b _ lam h)
    (fun x y hxy => by
      obtain ⟨i, c, hr, hP⟩ := exists_reflection hN hxy
      refine ⟨mirror i c, InHalf i c, hr, hP, fun u => ?_⟩
      convert shiftPartition_sq_le hr.involutive hr.swap (kineticMatrix_isSymm ε) (kineticMatrix_mirror ε i c) (posSemidef_mirror hε hN i c) hg b lam h u) v
  refine hle.trans_eq ?_
  have hc : u = fun _ => u 0 := funext fun x => eq_of_bond hu x
  rw [hc]
  simp only [shiftPartition, shiftExponent_const (row_sum hε) (col_sum hε)]

/-- The exponent of the law with the source `Av` is that with the shift `v`, up to `½⟨v,Av⟩`. -/
private theorem exponent_eq (ε lam h : ℝ) (v φ : TorusField N) :
    ∑ x, (∑ y, torusKineticKernel N ε (x - y) * v y) * φ x + ferroExponent (torusMatrix N ε lam 0) (fun _ => h) φ =
      (∑ x, v x * ∑ y, torusKineticKernel N ε (x - y) * v y) / 2 + shiftExponent (kineticMatrix N ε) lam h v φ := by
  have hsymm (x y : TorusSite N) : torusKineticKernel N ε (x - y) = torusKineticKernel N ε (y - x) :=
    neg_injective ((kineticMatrix_isSymm (N := N) ε).apply y x)
  have h1 : ∑ x, ∑ y, v x * torusKineticKernel N ε (x - y) * φ y = ∑ x, ∑ y, φ x * torusKineticKernel N ε (x - y) * v y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hsymm]; ring
  have h2 : ∑ x, (∑ y, torusKineticKernel N ε (x - y) * v y) * φ x = ∑ x, ∑ y, φ x * torusKineticKernel N ε (x - y) * v y :=
    sum_congr rfl fun x _ => by
      rw [sum_mul]
      exact sum_congr rfl fun y _ => by ring
  have h3 : ∑ x, v x * ∑ y, torusKineticKernel N ε (x - y) * v y = ∑ x, ∑ y, v x * torusKineticKernel N ε (x - y) * v y :=
    sum_congr rfl fun x _ => by simp only [mul_sum, mul_assoc]
  have h4 : ∑ x, ∑ y, torusMatrix N ε lam 0 x y * φ x * φ y = -(∑ x, ∑ y, φ x * torusKineticKernel N ε (x - y) * φ y) - lam * ∑ x, φ x ^ 2 := by
    rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have (y : TorusSite N) : torusMatrix N ε lam 0 x y * φ x * φ y = -(φ x * torusKineticKernel N ε (x - y) * φ y) - if x = y then lam * (φ x * φ y) else 0 := by
      rw [torusMatrix]
      split_ifs <;> simp only [Pi.zero_apply] <;> ring
    simp only [this, sum_sub_distrib, sum_neg_distrib, sum_ite_eq, mem_univ, ite_true, pow_two]
  have h5 : ∑ x, ∑ y, (φ x - v x) * kineticMatrix N ε x y * (φ y - v y) = -(∑ x, ∑ y, φ x * torusKineticKernel N ε (x - y) * φ y) +
      ∑ x, ∑ y, φ x * torusKineticKernel N ε (x - y) * v y + ∑ x, ∑ y, v x * torusKineticKernel N ε (x - y) * φ y -
      ∑ x, ∑ y, v x * torusKineticKernel N ε (x - y) * v y := by
    simp only [← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib, kineticMatrix]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [ferroExponent, shiftExponent, h2, h3, h4, h5, h1, sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

end GaussianDomination

open Phi44Eps.Proofs.GaussianDomination

/-- **Gaussian domination** (`Phi44Eps.GaussianDomination.Stmt`; for Lemma 5.9(i), line 1083). -/
theorem gaussianDomination : Phi44Eps.GaussianDomination.Stmt := by
  intro ε hε g lam h hg N _ hN v Av
  refine ⟨?_, ?_⟩
  · refine integrable_ferroLaw hg.1 _ _ _ (by fun_prop) ⟨1 + ∑ x, |Av x|, fun φ => ?_⟩
    have h0 : 0 ≤ ∑ x, |Av x| := sum_nonneg fun _ _ => abs_nonneg _
    have h1 : ∑ x, Av x * φ x ≤ (1 + ∑ x, |Av x|) * ∑ x, |φ x| := by
      rw [mul_sum]
      refine sum_le_sum fun x hx => (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      linarith [single_le_sum (f := fun x => |Av x|) (fun _ _ => abs_nonneg _) hx]
    rw [Real.abs_exp]
    exact (Real.exp_le_exp.mpr h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  · have hZ (w : TorusField N) : ∫ φ, Real.exp (∑ x, (∑ y, torusKineticKernel N ε (x - y) * w y) * φ x) * Real.exp (ferroExponent (torusMatrix N ε lam 0) (fun _ => h) φ)
        ∂ferroRef g (-lam) (TorusSite N) = Real.exp ((∑ x, w x * ∑ y, torusKineticKernel N ε (x - y) * w y) / 2) * shiftPartition g (-lam) (kineticMatrix N ε) lam h w := by
      simp only [← Real.exp_add, exponent_eq, shiftPartition]
      simp only [Real.exp_add, integral_const_mul]
    have h0 := hZ 0
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_mul, zero_div, Real.exp_zero, one_mul] at h0
    have hpos := shiftPartition_pos hg.1 (-lam) (kineticMatrix N ε) lam h 0
    rw [torusLaw, integral_ferroLaw hg.1, h0, hZ v, div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (shiftPartition_le_zero hε hN hg.1 _ _ _ v) (Real.exp_pos _).le

end Phi44Eps.Proofs
