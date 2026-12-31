module

public import Phi44.Statements.S7.WeightedLaplacianBound
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Weighted Laplacian comparison

The path estimate of paper lines 884–889 follows from the triangle inequality for the
square root of the sum of squared differences under translation.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem directional_energy {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) :
    (∑ x, f x * (2 * f x - f (x + a) - f (x - a))) = ∑ x, (f (x + a) - f x) ^ 2 := by
  have hsq : (∑ x, f (x + a) ^ 2) = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => f x ^ 2)
  have hcross : (∑ x, f x * f (x - a)) = ∑ x, f x * f (x + a) := by
    calc
      _ = ∑ x, f (x + a) * f (x + a - a) :=
        (Equiv.sum_comp (Equiv.addRight a) (fun x => f x * f (x - a))).symm
      _ = _ := by simp only [add_sub_cancel_right, mul_comm (f (_ + a))]
  have hl (x : TorusSite N) : f x * (2 * f x - f (x + a) - f (x - a)) =
      2 * f x ^ 2 - f x * f (x + a) - f x * f (x - a) := by ring
  have hr (x : TorusSite N) : (f (x + a) - f x) ^ 2 =
      f (x + a) ^ 2 + f x ^ 2 - 2 * (f x * f (x + a)) := by ring
  simp_rw [hl, hr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hcross]
  ring

public theorem convex_laplacian_energy {N : ℕ} [NeZero N] (f : TorusField N) :
    f ⬝ᵥ (-laplacian N *ᵥ f) = ∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2 := by
  simp only [dotProduct, neg_mulVec, Pi.neg_apply, laplacian_mulVec_apply]
  simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← directional_energy f (unitSite k)]
  apply Finset.sum_congr rfl
  intro x _
  ring

private noncomputable def shiftNorm {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) : ℝ :=
  ‖(WithLp.toLp 2 (fun x => f (x + a) - f x) : EuclideanSpace ℝ (TorusSite N))‖

private theorem shiftNorm_sq {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) :
    shiftNorm f a ^ 2 = ∑ x, (f (x + a) - f x) ^ 2 := by
  simp [shiftNorm, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

private theorem shiftNorm_add {N : ℕ} [NeZero N] (f : TorusField N) (a b : TorusSite N) :
    shiftNorm f (a + b) ≤ shiftNorm f a + shiftNorm f b := by
  let v : EuclideanSpace ℝ (TorusSite N) := WithLp.toLp 2 fun x => f ((x + a) + b) - f (x + a)
  have hv : ‖v‖ = shiftNorm f b := by
    simp only [v, shiftNorm, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Equiv.sum_comp (Equiv.addRight a) (fun x => ‖f (x + b) - f x‖ ^ 2))
  have he : (WithLp.toLp 2 (fun x => f (x + (a + b)) - f x) : EuclideanSpace ℝ (TorusSite N)) =
      WithLp.toLp 2 (fun x => f (x + a) - f x) + v := by
    ext x
    simp [v, ← add_assoc]
  unfold shiftNorm
  rw [he]
  exact (norm_add_le _ _).trans_eq (congrArg (_ + ·) hv)

private theorem shiftNorm_neg {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) :
    shiftNorm f (-a) = shiftNorm f a := by
  simp only [shiftNorm, PiLp.norm_eq_of_L2]
  congr 1
  calc
    _ = ∑ x, ‖f ((x + a) + -a) - f (x + a)‖ ^ 2 :=
      (Equiv.sum_comp (Equiv.addRight a) (fun x => ‖f (x + -a) - f x‖ ^ 2)).symm
    _ = _ := by simp only [add_neg_cancel_right, norm_sub_rev]

private theorem shiftNorm_nsmul {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) (n : ℕ) :
    shiftNorm f (n • a) ≤ n * shiftNorm f a := by
  induction n with
  | zero => simp [shiftNorm, PiLp.norm_eq_of_L2]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (shiftNorm_add f _ _).trans (add_le_add_left ih _)

private theorem shiftNorm_zsmul {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) (n : ℤ) :
    shiftNorm f (n • a) ≤ n.natAbs * shiftNorm f a := by
  cases n with
  | ofNat n => simpa using shiftNorm_nsmul f a n
  | negSucc n => simpa only [negSucc_zsmul, shiftNorm_neg, Int.natAbs_negSucc] using shiftNorm_nsmul f a (n + 1)

private theorem shiftNorm_sum {N : ℕ} [NeZero N] (f : TorusField N) {ι : Type*}
    (s : Finset ι) (a : ι → TorusSite N) :
    shiftNorm f (∑ k ∈ s, a k) ≤ ∑ k ∈ s, shiftNorm f (a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftNorm, PiLp.norm_eq_of_L2]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (shiftNorm_add f _ _).trans (add_le_add_right ih _)

private theorem shift_energy_le {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) :
    ∑ x, (f (x + a) - f x) ^ 2 ≤ (torusDist1 a 0 : ℝ) ^ 2 * (f ⬝ᵥ (-laplacian N *ᵥ f)) := by
  have ha : a = ∑ k : Fin 4, (a k).valMinAbs • unitSite (N := N) k := by
    ext j
    rw [Finset.sum_apply]
    symm
    rw [Finset.sum_eq_single j]
    · simp [unitSite, zsmul_eq_mul, ZMod.coe_valMinAbs]
    · intro k _ hkj
      simp [unitSite, Pi.single_eq_of_ne hkj.symm]
    · simp
  let E := f ⬝ᵥ (-laplacian N *ᵥ f)
  have hE : 0 ≤ E := by
    rw [show E = _ from convex_laplacian_energy f]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hunit (k : Fin 4) : shiftNorm f (unitSite k) ≤ √E := by
    have hn : 0 ≤ shiftNorm f (unitSite k) := norm_nonneg _
    rw [← Real.sqrt_sq hn, shiftNorm_sq]
    apply Real.sqrt_le_sqrt
    rw [show E = _ from convex_laplacian_energy f]
    exact Finset.single_le_sum (f := fun j : Fin 4 => ∑ x, (f (x + unitSite j) - f x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hb : shiftNorm f a ≤ (torusDist1 a 0 : ℝ) * √E := calc
    _ ≤ ∑ k : Fin 4, shiftNorm f ((a k).valMinAbs • unitSite k) := by
      conv_lhs => rw [ha]
      exact shiftNorm_sum f _ _
    _ ≤ ∑ k : Fin 4, (a k).valMinAbs.natAbs * √E :=
      Finset.sum_le_sum fun k _ => (shiftNorm_zsmul f _ _).trans
        (mul_le_mul_of_nonneg_left (hunit k) (Nat.cast_nonneg _))
    _ = _ := by
      rw [torusDist1, Nat.cast_sum, Finset.sum_mul]
      simp only [convex_cdist_eq, Pi.zero_apply, sub_zero]
  change _ ≤ (torusDist1 a 0 : ℝ) ^ 2 * E
  rw [← shiftNorm_sq, ← Real.sq_sqrt hE, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

public theorem boundsAtEveryFieldDeltaw_of (_h : SchurTest.Stmt) :
    BoundsAtEveryField.deltaw.Stmt := by
  intro r hr
  let K : ℝ := 2 / (r / 4) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * convexExpMass (r / 2), mul_pos hK (convexExpMass_pos (by positivity)), ?_⟩
  intro N _ w f hw
  have hterm (a : TorusSite N) :
      Real.exp (-r * torusDist 0 a) * (torusDist1 a 0 : ℝ) ^ 2 ≤
        K * Real.exp (-(r / 2) * torusDist 0 a) := by
    have hdist := convex_dist1_le a 0
    rw [torusDist_comm a 0] at hdist
    let d : ℝ := torusDist 0 a
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hexp := Real.pow_div_factorial_le_exp (x := r / 2 * d) (by positivity) 2
    norm_num at hexp
    have hscale : (torusDist1 a 0 : ℝ) ^ 2 ≤ K * Real.exp (r / 2 * d) := by
      calc
        _ ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdist 2
        _ = K * ((r / 2 * d) ^ 2 / 2) := by dsimp [K]; field_simp [hr.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp hK.le
    change Real.exp (-r * d) * _ ≤ K * Real.exp (-(r / 2) * d)
    calc
      _ ≤ Real.exp (-r * d) * (K * Real.exp (r / 2 * d)) :=
        mul_le_mul_of_nonneg_left hscale (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [weightedLaplacian_form, neg_neg]
  calc
    _ ≤ ∑ x, ∑ y, Real.exp (-r * torusDist x y) * (f x - f y) ^ 2 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      calc
        _ = w x * (Real.exp (-r * torusDist x y) * (f x - f y) ^ 2) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (hw x).2
    _ = ∑ a, Real.exp (-r * torusDist 0 a) * ∑ x, (f (x + a) - f x) ^ 2 := by
      have hshift (x : TorusSite N) :
          (∑ y, Real.exp (-r * torusDist x y) * (f x - f y) ^ 2) =
            ∑ a, Real.exp (-r * torusDist 0 a) * (f (x + a) - f x) ^ 2 := by
        rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y => Real.exp (-r * torusDist x y) * (f x - f y) ^ 2)]
        apply Finset.sum_congr rfl
        intro a _
        have hd := convex_dist_translate x 0 a
        simp only [zero_add, add_comm a x] at hd
        rw [show Equiv.addLeft x a = x + a from rfl, hd]
        congr 1
        ring
      simp_rw [hshift]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ a, (K * Real.exp (-(r / 2) * torusDist 0 a)) * (f ⬝ᵥ (-laplacian N *ᵥ f)) := by
      have hE : 0 ≤ f ⬝ᵥ (-laplacian N *ᵥ f) := by
        rw [convex_laplacian_energy]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine Finset.sum_le_sum fun a _ => ?_
      calc
        _ ≤ Real.exp (-r * torusDist 0 a) * ((torusDist1 a 0 : ℝ) ^ 2 * _) :=
          mul_le_mul_of_nonneg_left (shift_energy_le f a) (Real.exp_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hterm a) hE
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (convex_sum_exp _ (by positivity) (0 : TorusSite N)) hK.le)
      rw [convex_laplacian_energy]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Phi44.Proofs
