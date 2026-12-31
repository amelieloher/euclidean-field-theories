module

public import Phi44.Defs.S7b.LocalFactor
public import Phi44.Proofs.S7.Convex.Envelope
import Phi44.Proofs.S7b.Ord5.Taylor
import Mathlib.Tactic.Linarith

/-!
# Local scalar factors from Taylor data

This is the envelope estimate used for the table in paper lines
1441–1448. Four Taylor descents from order five use the rate
`r/16` and the growth factor `5z`.
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The factor cost for descending from order five to order one
at a fixed input rate. -/
@[expose] public noncomputable def ordFiveLocalCost (r : ℝ) : ℝ :=
  (1 + 2 * convexExpMass (r / 16)) ^ 4

private theorem ordFive_env_le_growing {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    {k : ℕ} (r : ℝ) (ys : Fin k → TorusSite N) (z : TorusField N) :
    env r w ys ≤ envGrowth r w ys z := by
  apply sum_le_sum
  intro x _
  refine le_mul_of_one_le_right (mul_nonneg (hw x) (Real.exp_nonneg _)) ?_
  have hself : torusDist x x = 0 := by simp [torusDist, cdist]
  have h := single_le_sum (f := fun u => Real.exp (-r * torusDist x u + |z u|))
    (fun _ _ => Real.exp_nonneg _) (mem_univ x)
  rw [hself, mul_zero, zero_add] at h
  exact (Real.one_le_exp (abs_nonneg _)).trans h

private theorem ordFive_envGrowth_nonneg {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    {k : ℕ} (r : ℝ) (ys : Fin k → TorusSite N) (z : TorusField N) :
    0 ≤ envGrowth r w ys z :=
  sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hw x) (Real.exp_nonneg _))
    (sum_nonneg fun _ _ => Real.exp_nonneg _)

private theorem ordFive_bound_cast {k k' : ℕ} (h : k = k')
    (F : TorusField N → ℝ) (ys : Fin k → TorusSite N) (z : TorusField N)
    (r B : ℝ) (w v : TorusField N) :
    (|derivEntry k' F z (ys ∘ Fin.cast h.symm)| ≤ B * envGrowth r w (ys ∘ Fin.cast h.symm) v) ↔
      (|derivEntry k F z ys| ≤ B * envGrowth r w ys v) := by
  subst k'
  rfl

/-- Bounds for the jets at zero and the fifth derivative everywhere imply
the scalar-factor bounds required by Corollary 7.12. -/
public theorem ordFive_factor_of_jets {F : TorusField N → ℝ} (hF : ContDiff ℝ ∞ F)
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    (hzero : ∀ k, 1 ≤ k → k ≤ 4 → ∀ ys, |derivEntry k F 0 ys| ≤ B * env r w ys)
    (hfive : ∀ z ys, |derivEntry 5 F z ys| ≤ B * envGrowth r w ys z) :
    IsLocalFactor (r / 16) 5 (B * ordFiveLocalCost r) w
      (fun z (_ : Fin 0 → TorusSite N) => F z) := by
  let M := convexExpMass (r / 16)
  let A := 1 + 2 * M
  have hM : 0 < M := convexExpMass_pos (by positivity)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hrmin (j : ℕ) (hj : j ≤ 4) : r / 16 ≤ r / (2 : ℝ) ^ j := by
    refine div_le_div_of_nonneg_left hr.le (by positivity) ?_
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hj
    norm_num at h
    exact h
  have hMass (q : ℝ) (hq : r / 16 ≤ q) (x : TorusSite N) :
      ∑ u, Real.exp (-q * torusDist x u) ≤ M := by
    refine (sum_le_sum fun u _ => ?_).trans (convex_sum_exp _ (by positivity) x)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq) (Real.sqrt_nonneg _))
  have hrate (j : ℕ) : r / (2 : ℝ) ^ (j + 1) = r / (2 : ℝ) ^ j / 2 := by rw [pow_succ, div_div]
  have hb (j : ℕ) (hj : j ≤ 4) (z : TorusField N) (ys : Fin (5 - j) → TorusSite N) :
      |derivEntry (5 - j) F z ys| ≤ (B * A ^ j) *
        envGrowth (r / (2 : ℝ) ^ j) w ys (((j : ℝ) + 1) • z) := by
    induction j generalizing z with
    | zero => simpa only [Nat.sub_zero, pow_zero, div_one, mul_one, Nat.cast_zero, zero_add, one_smul] using hfive z ys
    | succ j ih =>
      have hj' : j ≤ 4 := by omega
      have hk : 1 ≤ 5 - (j + 1) := by omega
      have hk' : 5 - (j + 1) ≤ 4 := by omega
      let q := r / (2 : ℝ) ^ j
      have hnext (x : TorusField N) (us : Fin (5 - (j + 1) + 1) → TorusSite N) :
          |derivEntry (5 - (j + 1) + 1) F x us| ≤ (B * A ^ j) * envGrowth q w us (((j : ℝ) + 1) • x) := by
        have he : 5 - (j + 1) + 1 = 5 - j := by omega
        exact (ordFive_bound_cast he F us x q _ w _).mp (ih hj' x (us ∘ Fin.cast he.symm))

      have hd := ordFive_taylor_descent hF (show 0 ≤ q by dsimp [q]; positivity)
        (show 0 ≤ (j : ℝ) + 1 by positivity) (show 0 ≤ B * A ^ j by positivity)
        (hMass (q / 2) (by rw [← hrate]; exact hrmin (j + 1) hj)) hw hnext z ys
      have hw₀ : |derivEntry (5 - (j + 1)) F 0 ys| ≤
          B * envGrowth (q / 2) w ys ((((j : ℝ) + 1) + 1) • z) := by
        apply (hzero _ hk hk' ys).trans
        apply mul_le_mul_of_nonneg_left _ hB
        apply (ordFive_env_le_growing hw r ys _).trans
        exact ordFive_envGrowth_mono (by
          rw [← hrate]
          exact div_le_self hr.le (one_le_pow₀ (by norm_num))) hw ys (fun _ => le_rfl)
      have hnorm := abs_add_le (derivEntry (5 - (j + 1)) F z ys - derivEntry (5 - (j + 1)) F 0 ys)
        (derivEntry (5 - (j + 1)) F 0 ys)
      rw [sub_add_cancel] at hnorm
      have hpow : 1 ≤ A ^ j := one_le_pow₀ hA
      have henv := ordFive_envGrowth_nonneg hw (q / 2) ys ((((j : ℝ) + 1) + 1) • z)
      have hsmall : B * envGrowth (q / 2) w ys ((((j : ℝ) + 1) + 1) • z) ≤
          (B * A ^ j) * envGrowth (q / 2) w ys ((((j : ℝ) + 1) + 1) • z) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hpow) henv
      refine hnorm.trans ((add_le_add hd (hw₀.trans hsmall)).trans_eq ?_)
      rw [hrate, pow_succ, Nat.cast_succ]
      change _ = B * (A ^ j * A) * envGrowth (q / 2) w ys ((((j : ℝ) + 1) + 1) • z)
      dsimp [A]
      ring
  refine ⟨fun _ => hF.differentiable (by simp), fun _ _ => ?_, by
    unfold ordFiveLocalCost
    positivity, ?_⟩
  · exact (hF.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  · intro i hi z us ys
    simp only [ite_true] at hi
    let j := 5 - i
    have hj : j ≤ 4 := by dsimp [j]; omega
    have hj' : 5 - j = i := by dsimp [j]; omega
    have hcast : Fin.append us ys = us := by
      funext a
      induction a using Fin.addCases with
      | left a => exact Fin.append_left _ _ a
      | right a => exact a.elim0
    rw [hcast]
    have h' := (ordFive_bound_cast hj'.symm F us z _ _ w _).mp
      (hb j hj z (us ∘ Fin.cast hj'))

    have hg : ∀ x, |((((j : ℝ) + 1) • z)) x| ≤ |((5 : ℝ) • z) x| := by
      intro x
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (show 0 ≤ (j : ℝ) + 1 by positivity),
        abs_of_nonneg (show 0 ≤ (5 : ℝ) by norm_num)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) (abs_nonneg _)
    have hcost : B * A ^ j ≤ B * ordFiveLocalCost r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hj) hB
    exact h'.trans (mul_le_mul hcost (ordFive_envGrowth_mono (hrmin j hj) hw us hg)
      (ordFive_envGrowth_nonneg hw _ _ _) (by unfold ordFiveLocalCost; positivity))

end Phi44.Proofs
