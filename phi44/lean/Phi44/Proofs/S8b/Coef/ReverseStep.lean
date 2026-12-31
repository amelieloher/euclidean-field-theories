module

public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariance contractions for Proposition 8.12

The covariance at the next level can be written through the current conditional
mean, with the long line `C_m - Γ_m` (paper line 2130).
-/

open Matrix

namespace Phi44.Proofs

private theorem coef_condMean_side_cast {D E : ℕ} [NeZero D] [NeZero E] (h : D = E)
    (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (x : TorusSite (b ^ (m - 0) * D)) (y : TorusSite D) :
    condMean b 0 m D ν t x y = condMean b 0 m E ν t
      (siteCast (congrArg (fun N => b ^ (m - 0) * N) h) x) (siteCast h y) := by
  subst E
  rfl

private theorem coef_siteCast_symm_trans {D E F : ℕ} (h : D = E) (h' : D = F)
    (x : TorusSite D) :
    siteCast (h.symm.trans h') (siteCast h x) = siteCast h' x := by
  subst E F
  rfl

/-- After transporting the fine sites to the common level-zero torus, the
two covariances are contractions with the same conditional mean. -/
public theorem coef_covariance_reverse
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt)
    (b : ℕ) [NeZero b] (hb : Odd b) (N m : ℕ) [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    let e := (siteCast (levelZero_side_eq b m N)).symm
    let J := (condMean b 0 m (b * N) ν t).submatrix e id
    levelZeroCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) =
      J * (refCov b m (b * N) ν t - refGamma b m N ν t) * Jᵀ ∧
    (levelZeroCov b m (b * N) ν t).submatrix e e = J * refCov b m (b * N) ν t * Jᵀ := by
  intro e J
  let t' := (b : ℝ) ^ 2 * t
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have ht' : 0 < t' := mul_pos (sq_pos_of_ne_zero hb') ht
  have he : condMean b 0 (m + 1) N ν t' = J * refJ b m N ν t := by
    ext x y
    have hh := (hc b hb N ν t' hν ht').1 0 m (m + 1) (Nat.zero_le m) m.le_succ x y
    simp only [show m + 1 - m = 1 by omega, pow_one,
      show t' / (b : ℝ) ^ 2 = t by dsimp [t']; field_simp] at hh
    rw [hh, Matrix.mul_apply]
    have hside : b ^ (m + 1 - m) * N = b * N := by
      rw [show m + 1 - m = 1 by omega, pow_one]
    refine Fintype.sum_equiv (siteCast hside) _ _ fun z => ?_
    have hlink := (hc b hb N ν t hν ht).2.2 m (siteCast hside z) y
    rw [hlink]
    have hz : (siteCast (by simp : b * N = b ^ (m + 1 - m) * N)) (siteCast hside z) = z := by
      exact (siteCast hside).symm_apply_apply z
    rw [hz, coef_condMean_side_cast hside]
    congr 2
    exact coef_siteCast_symm_trans
      ((levelZero_side_eq b m N).symm.trans (congrArg (fun S => b ^ (m - 0) * S) hside.symm))
      (levelZero_side_eq b m N).symm x
  have hr' := (hr b hb N m ν t hν ht).2.1
  have hr'' : refJ b m N ν t * refCov b (m + 1) N ν t' * (refJ b m N ν t)ᵀ =
      refCov b m (b * N) ν t - refGamma b m N ν t := eq_sub_of_add_eq' hr'.symm
  constructor
  · change levelZeroCov b (m + 1) N ν t' = _
    rw [levelZeroCov, he, transpose_mul]
    calc
      _ = J * (refJ b m N ν t * refCov b (m + 1) N ν t' * (refJ b m N ν t)ᵀ) * Jᵀ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr'']
  · simp only [levelZeroCov, J, Matrix.transpose_submatrix]
    rfl

/-- The covariance drop at level zero is the sandwiched conditional covariance. -/
public theorem coef_stepDecrease_one
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt)
    (b : ℕ) [NeZero b] (hb : Odd b) (N m : ℕ) [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    let e := (siteCast (levelZero_side_eq b m N)).symm
    let J := (condMean b 0 m (b * N) ν t).submatrix e id
    stepDecrease b m N ν t 1 = J * refGamma b m N ν t * Jᵀ := by
  intro e J
  obtain ⟨hnext, hprev⟩ := coef_covariance_reverse hr hc b hb N m ν t hν ht
  change _ = _ at hnext hprev
  have hD : stepDecrease b m N ν t 1 =
      (levelZeroCov b m (b * N) ν t).submatrix e e -
        levelZeroCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) := by
    ext x y
    simp only [stepDecrease, Matrix.of_apply, pow_one, Matrix.sub_apply, Matrix.submatrix_apply, e]
  rw [hD, hprev, hnext, Matrix.mul_sub, Matrix.sub_mul, sub_sub_cancel]

end Phi44.Proofs
