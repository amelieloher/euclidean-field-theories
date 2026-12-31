module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.S20.Kernels.Weight

/-!
# Translation estimates on the torus

The zero-sum convolution estimate used in e.lower.smooth (paper line 8855)
follows from the triangle inequality and telescoping along lattice steps.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerSmoothing

variable {N : ℕ} [NeZero N]

private abbrev euclidean (v : TorusField N) : EuclideanSpace ℝ (TorusSite N) :=
  WithLp.toLp 2 v

private theorem euclidean_norm (v : TorusField N) : ‖euclidean v‖ = √(sqNorm v) := by
  rw [PiLp.norm_eq_of_L2, sqNorm]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem norm_shift (v : TorusField N) (a : TorusSite N) :
    ‖euclidean (fun x => v (x + a))‖ = ‖euclidean v‖ := by
  rw [euclidean_norm, euclidean_norm, sqNorm, sqNorm]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight a) (fun x => v x ^ 2)

private noncomputable def delta (v : TorusField N) (a : TorusSite N) : ℝ :=
  ‖euclidean (fun x => v (x + a) - v x)‖

private theorem delta_zero (v : TorusField N) : delta v 0 = 0 := by
  unfold delta
  have h : (fun x => v (x + (0 : TorusSite N)) - v x) = 0 := by ext x; simp
  rw [h]
  exact norm_zero

private theorem delta_add (v : TorusField N) (a b : TorusSite N) :
    delta v (a + b) ≤ delta v a + delta v b := by
  have h : euclidean (fun x => v (x + (a + b)) - v x) =
      euclidean (fun x => v ((x + b) + a) - v (x + b)) +
      euclidean (fun x => v (x + b) - v x) := by
    ext x
    change v (x + (a + b)) - v x = v ((x + b) + a) - v (x + b) + (v (x + b) - v x)
    rw [show x + (a + b) = (x + b) + a by abel]
    ring
  unfold delta
  rw [h]
  exact (norm_add_le _ _).trans_eq (congrArg (fun q => q + _) (norm_shift (fun x => v (x + a) - v x) b))

private theorem delta_neg (v : TorusField N) (a : TorusSite N) : delta v (-a) = delta v a := by
  have h : euclidean (fun x => v (x + -a) - v x) =
      -euclidean (fun x => v ((x + -a) + a) - v (x + -a)) := by
    ext x
    change v (x + -a) - v x = -(v ((x + -a) + a) - v (x + -a))
    rw [add_assoc, neg_add_cancel, add_zero]
    ring
  unfold delta
  rw [h, norm_neg, norm_shift (fun x => v (x + a) - v x) (-a)]

private theorem delta_nsmul (v : TorusField N) (a : TorusSite N) (n : ℕ) :
    delta v (n • a) ≤ n * delta v a := by
  induction n with
  | zero => simp [delta_zero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (delta_add v _ _).trans (add_le_add_left ih _)

private theorem delta_zsmul (v : TorusField N) (a : TorusSite N) (n : ℤ) :
    delta v (n • a) ≤ |(n : ℝ)| * delta v a := by
  cases n with
  | ofNat n => simpa using delta_nsmul v a n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, neg_zsmul, delta_neg]
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), natCast_zsmul]
    exact delta_nsmul v a (n + 1)

private theorem delta_sum {ι : Type*} (v : TorusField N) (s : Finset ι) (a : ι → TorusSite N) :
    delta v (∑ i ∈ s, a i) ≤ ∑ i ∈ s, delta v (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delta_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (delta_add v _ _).trans (add_le_add_right ih _)

omit [NeZero N] in
private theorem coord_sum (a : TorusSite N) :
    (∑ i : Fin 3, (torusRep a i) • (Pi.single i 1 : TorusSite N)) = a := by
  classical
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single j]
  · simpa [Pi.single_eq_same, zsmul_eq_mul] using (show ((torusRep a j : ℤ) : ZMod N) = a j from congrFun (torusProj_torusRep a) j)
  · intro i _ hi
    simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

private theorem delta_le (B : LowerBlock) (v : B.Fld) (a : TorusSite B.N) :
    delta v a ≤ 3 * torusNorm a * √(B.sqGrad v) := by
  calc delta v a ≤ ∑ i : Fin 3, delta v ((torusRep a i) • (Pi.single i 1 : TorusSite B.N)) := by
        have h := delta_sum v (univ : Finset (Fin 3)) (fun i => (torusRep a i) • (Pi.single i 1 : TorusSite B.N))
        rwa [coord_sum a] at h
    _ ≤ ∑ i : Fin 3, torusNorm a * √(B.sqGrad v) := by
      apply sum_le_sum
      intro i _
      refine (delta_zsmul v _ _).trans (mul_le_mul (LowerKernel.abs_torusRep_le a i) ?_ (norm_nonneg _) (norm_nonneg _))
      rw [delta, euclidean_norm]
      apply Real.sqrt_le_sqrt
      exact single_le_sum (f := fun i : Fin 3 => sqNorm (torusDiff i v))
        (fun j _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    _ = _ := by simp; ring

private theorem conv_eq (q v : TorusField N) (x : TorusSite N) :
    (Matrix.circulant q *ᵥ v) x = ∑ y, q y * v (x - y) := by
  exact LowerKernel.conv_comm q v x

/-- The norm of convolution is at most the kernel's absolute mass times the norm. -/
theorem conv_norm_le (q v : TorusField N) :
    √(sqNorm (Matrix.circulant q *ᵥ v)) ≤ (∑ y, |q y|) * √(sqNorm v) := by
  have h : euclidean (Matrix.circulant q *ᵥ v) = ∑ y, q y • euclidean (fun x => v (x - y)) := by
    ext x
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using conv_eq q v x
  rw [← euclidean_norm, ← euclidean_norm, h, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have he : (fun x => v (x - y)) = (fun x => v (x + -y)) := by
    funext x
    rw [sub_eq_add_neg]
  rw [he]
  rw [norm_shift]

/-- Subtracting the constant field in each summand makes the first moment sufficient. -/
theorem conv_grad_le (B : LowerBlock) (q v : B.Fld) (hq : ∑ y, q y = 0) :
    √(sqNorm (Matrix.circulant q *ᵥ v)) ≤ (∑ y, |q y| * torusNorm y) * (3 * √(B.sqGrad v)) := by
  have h : euclidean (Matrix.circulant q *ᵥ v) =
      ∑ y, q y • euclidean (fun x => v (x - y) - v x) := by
    ext x
    change (Matrix.circulant q *ᵥ v) x = (∑ y, q y • euclidean (fun x => v (x - y) - v x)) x
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change (Matrix.circulant q *ᵥ v) x = ∑ y, q y * (v (x - y) - v x)
    rw [conv_eq]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq, zero_mul, sub_zero]
  rw [← euclidean_norm, h, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have he : (fun x => v (x - y) - v x) = (fun x => v (x + -y) - v x) := by
    funext x
    rw [sub_eq_add_neg x y]
  rw [he]
  change |q y| * delta v (-y) ≤ _
  rw [delta_neg]
  calc _ ≤ |q y| * (3 * torusNorm y * √(B.sqGrad v)) := mul_le_mul_of_nonneg_left (delta_le B v y) (abs_nonneg _)
    _ = _ := by ring

end Phi44Eps.Proofs.LowerSmoothing
