module

public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Phi44.Proofs.S1011.Cum.Tensor

/-!
# Fourth tensor contraction and column transport

The finite sums in Lemma 11.7, paper lines 3740–3746.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

theorem contract_row_bound {k N N' : ℕ} [NeZero N] [NeZero N']
    (J : Fin k → Matrix (TorusSite N) (TorusSite N') ℝ)
    (F : (Fin k → TorusSite N) → ℝ) (y : Fin k → TorusSite N')
    (D : ℝ) (hF : ∀ x, |F x| ≤ D) :
    |contract J F y| ≤ D * ∏ j, (∑ x, |J j x (y j)|) := by
  unfold contract
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : Fin k → TorusSite N, D * ∏ j, |J j (x j) (y j)| := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_right (hF x) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, Fintype.prod_sum (fun j (x : TorusSite N) => |J j x (y j)|)]

/-- Contracting a quartic profile with four identical matrices is the
profile of the product matrix. -/
theorem contract_profile {k N N' L : ℕ} [NeZero N] [NeZero N'] [NeZero L]
    (A : Matrix (TorusSite N) (TorusSite N') ℝ)
    (B : Matrix (TorusSite L) (TorusSite N) ℝ) (y : Fin k → TorusSite N') :
    contract (fun _ => A) (fun u => ∑ x, ∏ j, B x (u j)) y =
      ∑ x, ∏ j, (B * A) x (y j) := by
  unfold contract
  simp_rw [Finset.sum_mul, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [Matrix.mul_apply, Fintype.prod_sum]

/-- Two successive contractions combine by matrix multiplication. -/
theorem contract_compose {k N N' N'' : ℕ} [NeZero N] [NeZero N'] [NeZero N'']
    (A : Fin k → Matrix (TorusSite N) (TorusSite N') ℝ)
    (B : Fin k → Matrix (TorusSite N') (TorusSite N'') ℝ)
    (F : (Fin k → TorusSite N) → ℝ) (z : Fin k → TorusSite N'') :
    contract B (contract A F) z = contract (fun j => A j * B j) F z := by
  unfold contract
  simp_rw [Finset.sum_mul, mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]

/-- Equation 3674 on the diagonal, for the two transported covariance
products. -/
theorem contract_profile_diagonal {L N M : ℕ} [NeZero L] [NeZero N] [NeZero M]
    (J : Matrix (TorusSite M) (TorusSite N) ℝ)
    (C D : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : Matrix (TorusSite L) (TorusSite M) ℝ) (y : TorusSite M)
    (hC : Cᵀ = C) (hD : Dᵀ = D) :
    contract (fun _ : Fin 4 => C * Jᵀ)
        (fun u => ∑ x, ∏ j, (K * J) x (u j)) (fun _ => y) -
      contract (fun _ : Fin 4 => D * Jᵀ)
        (fun u => ∑ x, ∏ j, (K * J) x (u j)) (fun _ => y) =
      ∑ x, ((((J * C * Jᵀ) * Kᵀ) y x) ^ 4 - (((J * D * Jᵀ) * Kᵀ) y x) ^ 4) := by
  rw [contract_profile, contract_profile, Finset.sum_sub_distrib]
  have hcol (A : Matrix (TorusSite N) (TorusSite N) ℝ) (hA : Aᵀ = A)
      (x : TorusSite L) :
      ((J * A * Jᵀ) * Kᵀ) y x = ((K * J) * (A * Jᵀ)) x y := by
    change (((J * A * Jᵀ) * Kᵀ)ᵀ) x y = _
    have hmat : ((J * A * Jᵀ) * Kᵀ)ᵀ = (K * J) * (A * Jᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
    exact congrFun (congrFun hmat x) y
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcol C hC, hcol D hD]

/-- Fourth-power mass of a weighted sum of columns. This yields the terminal
bound of line 3748 from the row bound and the uniform fourth-power column mass. -/
theorem row_mul_column_mass {X Y : Type*} [Fintype X] [Fintype Y]
    (w : Y → ℝ) (G : Y → X → ℝ) (B : ℝ)
    (hG : ∀ y, (∑ x, (G y x) ^ 4) ≤ B) :
    (∑ x, (∑ y, w y * G y x) ^ 4) ≤ (∑ y, |w y|) ^ 4 * B := by
  classical
  let R := ∑ y, |w y|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases hR.eq_or_lt with hzero | hpos
  · have hw (y : Y) : w y = 0 := by
      have hy : |w y| ≤ R := Finset.single_le_sum (f := fun z => |w z|)
        (fun z _ => abs_nonneg _) (Finset.mem_univ y)
      exact abs_eq_zero.mp (le_antisymm (hy.trans_eq hzero.symm) (abs_nonneg _))
    simp [hw]
  · let p (y : Y) := |w y| / R
    have hp : (∑ y, p y) = 1 := by
      dsimp only [p]
      rw [← Finset.sum_div, div_self hpos.ne']
    have hpn (y : Y) : 0 ≤ p y := div_nonneg (abs_nonneg _) hR
    have hpoint (x : X) :
        (∑ y, w y * G y x) ^ 4 ≤ R ^ 4 * ∑ y, p y * (G y x) ^ 4 := by
      have hh := (convexOn_pow (𝕜 := ℝ) 4).map_sum_le
        (t := Finset.univ) (w := p) (p := fun y => |G y x|)
        (fun y _ => hpn y) hp (fun y _ => abs_nonneg _)
      calc
        _ = |∑ y, w y * G y x| ^ 4 := (Even.pow_abs (by decide : Even 4) _).symm
        _ ≤ (∑ y, |w y| * |G y x|) ^ 4 := by
          apply pow_le_pow_left₀ (abs_nonneg _) _ 4
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun y => w y * G y x) Finset.univ
        _ = R ^ 4 * (∑ y, p y • |G y x|) ^ 4 := by
          rw [← mul_pow, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp [p]
          field_simp [hpos.ne']
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hh (pow_nonneg hR 4)
          simpa only [smul_eq_mul, Even.pow_abs (by decide : Even 4)] using h
    calc
      _ ≤ ∑ x, R ^ 4 * ∑ y, p y * (G y x) ^ 4 := Finset.sum_le_sum fun x _ => hpoint x
      _ = R ^ 4 * ∑ y, p y * ∑ x, (G y x) ^ 4 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR 4)
        calc
          _ ≤ ∑ y, p y * B := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hG y) (hpn y)
          _ = B := by rw [← Finset.sum_mul, hp, one_mul]

end Phi44.Proofs.Cum
