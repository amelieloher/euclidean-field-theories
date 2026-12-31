module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8b.Zstep.Remainder

/-! # The conserved total and weighted mass projection (paper lines 2239–2245) -/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs

variable {N N' : ℕ} [NeZero N] [NeZero N']

/-- A translation-invariant matrix of zero total kills constants. The total
remains zero after contraction by a map that preserves constants. -/
public theorem zstep_contracted_total_zero
    {F : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hF : MatrixTranslationInvariant F) (ht : matrixTotal F = 0)
    {J : Matrix (TorusSite N) (TorusSite N') ℝ} {c : ℝ}
    (hJ : J *ᵥ (fun _ => 1) = fun _ => c) :
    matrixTotal (Jᵀ * F * J) = 0 := by
  have hr (x : TorusSite N) : (∑ y, F x y) = 0 := by
    calc
      _ = ∑ y, F x (y + x) := (Equiv.sum_comp (Equiv.addRight x) (F x)).symm
      _ = ∑ y, F 0 y := Finset.sum_congr rfl fun y _ => by
        simpa only [zero_add] using hF x 0 y
      _ = 0 := ht
  have hFc : F *ᵥ (fun _ => c) = 0 := by
    funext x
    change (∑ y, F x y * c) = 0
    rw [← Finset.sum_mul, hr, zero_mul]
  have h := congrFun (show (Jᵀ * F * J) *ᵥ (fun _ => 1) = 0 by
    rw [← Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec, hFc, Matrix.mulVec_zero]) 0
  simpa only [matrixTotal, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using h

/-- Subtracting the mass term fixed by the total retains the leading row
contraction and only multiplies the double-rate error by a fixed constant. -/
public theorem zstep_mass_projected_rows
    {r z ε L W : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    {A P T R : Matrix (TorusSite N) (TorusSite N) ℝ}
    (hA : ∀ x y, A x y = z * T x y + P x y + R x y)
    (hP : matrixTotal P = 0)
    (hT : 1 / 9 ≤ matrixTotal T)
    (hProw : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |P x y| ≤ L)
    (hTrow : ∀ x, ∑ y, Real.exp (r * torusDist x y) * |T x y| ≤ W)
    (hR : ∀ x y, |R x y| ≤ ε * env (2 * r) 1 ![x, y]) :
    let U := ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2
    let z' := matrixTotal A / matrixTotal T
    |z' - z| ≤ 9 * ε * U ∧
      ∀ x, ∑ y, Real.exp (r * torusDist x y) * |A x y - z' * T x y| ≤
        L + ε * U * (1 + 9 * W) := by
  dsimp only
  let U := ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2
  let z' := matrixTotal A / matrixTotal T
  have ht : 0 < matrixTotal T := by linarith
  have hRow (x : TorusSite N) : ∑ y, Real.exp (r * torusDist x y) * |R x y| ≤ ε * U := by
    have hh := mul_le_mul_of_nonneg_left (zstep_weighted_env_le hr x) hε
    rw [Finset.mul_sum] at hh
    refine le_trans (Finset.sum_le_sum (g := fun y => ε *
      (Real.exp (r * torusDist x y) * env (2 * r) 1 ![x, y])) (fun y _ => ?_)) hh
    rw [mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (hR x y) (Real.exp_nonneg _)
  have htotal : |matrixTotal R| ≤ ε * U := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (fun y _ => ?_)) (hRow 0)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg hr.le (Real.sqrt_nonneg _)))
  have he : z' - z = matrixTotal R / matrixTotal T := by
    have hh : matrixTotal A = z * matrixTotal T + matrixTotal R := by
      unfold matrixTotal
      simp_rw [hA, Finset.sum_add_distrib, ← Finset.mul_sum]
      change z * matrixTotal T + matrixTotal P + matrixTotal R = _
      rw [hP, add_zero]
      rfl
    dsimp [z']
    rw [hh]
    field_simp
    ring
  have hz : |z' - z| ≤ 9 * ε * U := by
    rw [he, abs_div, abs_of_pos ht]
    apply (div_le_iff₀ ht).2
    refine htotal.trans ?_
    have hh := mul_le_mul_of_nonneg_left hT (show 0 ≤ 9 * ε * U by dsimp [U]; positivity)
    linarith only [hh]
  refine ⟨hz, ?_⟩
  intro x
  have hh (y : TorusSite N) :
      |A x y - z' * T x y| ≤ |P x y| + |R x y| + |z' - z| * |T x y| := by
    have heq : A x y - z' * T x y = (P x y + R x y) - (z' - z) * T x y := by
      rw [hA]
      ring
    rw [heq, ← abs_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le ..) le_rfl)
  have hsum : ∑ y, Real.exp (r * torusDist x y) * |A x y - z' * T x y| ≤
      (∑ y, Real.exp (r * torusDist x y) * |P x y|) +
      (∑ y, Real.exp (r * torusDist x y) * |R x y|) +
      |z' - z| * ∑ y, Real.exp (r * torusDist x y) * |T x y| := by
    simp_rw [Finset.mul_sum, mul_left_comm |z' - z|, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hh y) (Real.exp_nonneg _)
  refine hsum.trans ?_
  have htail := mul_le_mul hz (hTrow x)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
    (show 0 ≤ 9 * ε * U by dsimp [U]; positivity)
  linarith only [hProw x, hRow x, htail]

end Phi44.Proofs
