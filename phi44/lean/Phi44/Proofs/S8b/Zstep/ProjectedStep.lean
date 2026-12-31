module

public import Phi44.Defs.S8b.BareDerivative
import Phi44.Proofs.S8b.Zstep.Projection
import Phi44.Proofs.S8b.Zstep.AverageBounds

/-! # The Wick correction and the weighted mass projection (paper lines 2237–2245) -/

open Finset Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {A J T S E : Matrix (TorusSite N) (TorusSite N) ℝ}

/-- Assemble the double-rate errors at the new stiffness. The contracted
fine remainder contributes its original row bound and has zero total.
The Wick correction contributes explicitly to the new mass coefficient. -/
public theorem zstep_projected_step {r q z g β L W V U : ℝ} (hr : 0 < r)
    (hq : 0 < q) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hT : 1 / 9 ≤ matrixTotal T) (hJ : matrixTotal J = 0)
    (hWick : matrixTotal S = q * g * β / 3 * matrixTotal T)
    (hA : ∀ x y, q * A x y = z * q * T x y + J x y - z * S x y + E x y)
    (hJrow : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |J x y| ≤ L)
    (hTrow : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |T x y| ≤ W)
    (hS : ∀ x y, |S x y| ≤ V * env (2 * r) 1 ![x, y])
    (hE : ∀ x y, |E x y| ≤ U * env (2 * r) 1 ![x, y]) :
    let M := ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2
    let z' := matrixTotal A / matrixTotal T
    |z' - z * (1 - β * g / 3)| ≤ 9 * (U / q) * M ∧
      ∀ x, ∑ y, Real.exp (r * torusDist x y) * |A x y - z' * T x y| ≤
        L / q + ((|z| * V + U) / q) * M * (1 + 9 * W) := by
  dsimp only
  let M := ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2
  have ht : 0 < matrixTotal T := by linarith
  have hsum : q * matrixTotal A =
      z * q * matrixTotal T + matrixTotal J - z * matrixTotal S + matrixTotal E := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => hA 0 y)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
    exact hh
  have hid : matrixTotal A / matrixTotal T - z * (1 - β * g / 3) =
      matrixTotal E / (q * matrixTotal T) := by
    apply (eq_div_iff (mul_ne_zero hq.ne' ht.ne')).2
    calc
      _ = q * matrixTotal A - z * (1 - β * g / 3) * (q * matrixTotal T) := by
        field_simp [ht.ne']
      _ = matrixTotal E := by rw [hsum, hJ, hWick]; ring
  constructor
  · rw [hid, abs_div, abs_of_pos (mul_pos hq ht)]
    apply (div_le_iff₀ (mul_pos hq ht)).mpr
    have hu := zstep_matrixTotal_le_of_env hr hU hE
    have hmul := mul_le_mul_of_nonneg_left hT (show 0 ≤ 9 * U * M by dsimp [M]; positivity)
    change |matrixTotal E| ≤ _
    have eq : 9 * (U / q) * M * (q * matrixTotal T) = 9 * U * M * matrixTotal T := by
      field_simp [hq.ne']
    rw [eq]
    exact hu.trans (by dsimp only [M] at hmul ⊢; linarith only [hmul])
  let J' : Matrix (TorusSite N) (TorusSite N) ℝ := fun x y => J x y / q
  let E' : Matrix (TorusSite N) (TorusSite N) ℝ := fun x y => (E x y - z * S x y) / q
  have hA' (x y : TorusSite N) : A x y = z * T x y + J' x y + E' x y := by
    dsimp [J', E']
    field_simp [hq.ne']
    linear_combination hA x y
  have hJ' : matrixTotal J' = 0 := by
    simp only [matrixTotal, J', ← Finset.sum_div]
    change matrixTotal J / q = 0
    rw [hJ, zero_div]
  have hJrow' (x : TorusSite N) :
      ∑ y, Real.exp (r * torusDist x y) * |J' x y| ≤ L / q := by
    simp only [J', abs_div, abs_of_pos hq, ← mul_div_assoc, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hJrow x) hq.le
  have hE' (x y : TorusSite N) : |E' x y| ≤ ((|z| * V + U) / q) * env (2 * r) 1 ![x, y] := by
    dsimp only [E']
    rw [abs_div, abs_of_pos hq, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hq.le
    refine (abs_sub ..).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    exact (add_le_add (hE x y) (mul_le_mul_of_nonneg_left (hS x y) (abs_nonneg _))).trans_eq (add_comm _ _)
  exact (zstep_mass_projected_rows hr (by positivity) hA' hJ' hT hJrow' hTrow hE').2

end Phi44.Proofs
