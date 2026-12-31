module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Periodization of the nearest-neighbour walk

The finite-step kernel on the torus sums the infinite-lattice kernel over
the lifts of its endpoint, as used in paper lines 710–712.
-/

namespace Phi44.Proofs

open Function

/-- A walk of length `j` cannot move more than `j` in any coordinate. -/
public theorem walk_eq_zero_outside_box (j : ℕ) (x : Site) (hx : x ∉ box j) :
    randomWalkKernel j x = 0 := by
  induction j generalizing x with
  | zero =>
    rw [randomWalkKernel_zero, ite_eq_right]
    rintro rfl
    exact hx (by simp [box, Pi.zero_def])
  | succ j ih =>
    have hout (k : Fin 4) (ε : ℤ) (hε : |ε| ≤ 1) : x + ε • unitVec k ∉ box j := by
      intro h
      apply hx
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at h ⊢
      intro i
      specialize h i
      have hb : |ε * unitVec k i| ≤ 1 := by
        by_cases hi : i = k
        · subst i
          simpa [unitVec] using hε
        · simp [unitVec, Pi.single_eq_of_ne hi]
      change -(j : ℤ) ≤ x i + ε * unitVec k i ∧ x i + ε * unitVec k i ≤ (j : ℤ) at h
      push_cast
      exact ⟨by linarith [(abs_le.mp hb).2, h.1], by linarith [(abs_le.mp hb).1, h.2]⟩
    have hp (k : Fin 4) : randomWalkKernel j (x + unitVec k) = 0 :=
      ih _ (by simpa only [one_smul] using hout k 1 (by norm_num))
    have hm (k : Fin 4) : randomWalkKernel j (x - unitVec k) = 0 :=
      ih _ (by simpa only [neg_smul, one_smul, sub_eq_add_neg] using hout k (-1) (by norm_num))
    simp [randomWalkKernel, hp, hm]

private theorem walk_summable_lifts (N : ℕ) [NeZero N] (j : ℕ) (a : Site) :
    Summable (fun v : Site => randomWalkKernel j (a + (N : ℤ) • v)) := by
  apply summable_of_hasFiniteSupport
  have hinj : Injective (fun v : Site => a + (N : ℤ) • v) := by
    intro v w h
    funext i
    have hi : a i + (N : ℤ) * v i = a i + (N : ℤ) * w i := congrFun h i
    exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne N) (add_left_cancel hi)
  apply ((box j).finite_toSet.preimage hinj.injOn).subset
  intro v hv
  exact Classical.not_not.mp (not_imp_not.mpr (walk_eq_zero_outside_box j _) hv)

private def wrapWalkSite (N : ℕ) (a : Site) : TorusSite N := fun i => (a i : ZMod N)

private theorem wrapWalkSite_lift (N : ℕ) [NeZero N] (z : TorusSite N) :
    wrapWalkSite N (liftSite z) = z := by
  funext i
  simp [wrapWalkSite, liftSite]

private theorem wrapWalkSite_period (N : ℕ) (a v : Site) :
    wrapWalkSite N (a + (N : ℤ) • v) = wrapWalkSite N a := by
  funext i
  change ((a i + (N : ℤ) * v i : ℤ) : ZMod N) = _
  push_cast
  simp [wrapWalkSite]

private theorem walk_tsum_same_class (N : ℕ) (j : ℕ) (a b : Site)
    (h : wrapWalkSite N a = wrapWalkSite N b) :
    (∑' v : Site, randomWalkKernel j (a + (N : ℤ) • v)) =
      ∑' v : Site, randomWalkKernel j (b + (N : ℤ) • v) := by
  have hd (i : Fin 4) : (N : ℤ) ∣ a i - b i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h.symm i)
  choose c hc using hd
  have ha : a = b + (N : ℤ) • c := by
    funext i
    exact sub_eq_iff_eq_add'.mp (hc i)
  rw [ha]
  simpa only [Equiv.coe_addLeft, smul_add, add_assoc] using
    (Equiv.addLeft c).tsum_eq (fun v => randomWalkKernel j (b + (N : ℤ) • v))

private theorem wrapWalkSite_unit (N : ℕ) (k : Fin 4) :
    wrapWalkSite N (unitVec k) = unitSite k := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [wrapWalkSite, unitVec, unitSite]
  · simp [wrapWalkSite, unitVec, unitSite, Pi.single_eq_of_ne hi]

private theorem walk_transition_apply (N : ℕ) [NeZero N] (w z : TorusSite N) :
    (1 + (8 : ℝ)⁻¹ • laplacian N) w z =
      (1 / 8 : ℝ) * ∑ k, ((if w = z - unitSite k then 1 else 0) +
        (if w = z + unitSite k then 1 else 0)) := by
  classical
  have h₁ (k : Fin 4) : (z = w + unitSite k) ↔ w = z - unitSite k := by
    rw [eq_sub_iff_add_eq, eq_comm]
  have h₂ (k : Fin 4) : (z = w - unitSite k) ↔ w = z + unitSite k := by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, laplacian,
    Matrix.of_apply, h₁, h₂, eq_comm (a := w) (b := z)]
  ring_nf
  split_ifs <;> ring

private theorem walk_pow_succ (N : ℕ) [NeZero N] (j : ℕ) (z : TorusSite N) :
    let P : Matrix (TorusSite N) (TorusSite N) ℝ := 1 + (8 : ℝ)⁻¹ • laplacian N
    (P ^ (j + 1)) 0 z = (1 / 8 : ℝ) *
      ∑ k, ((P ^ j) 0 (z - unitSite k) + (P ^ j) 0 (z + unitSite k)) := by
  classical
  intro P
  rw [pow_succ, Matrix.mul_apply]
  have h (w : TorusSite N) :
      (P ^ j) 0 w * P w z = (1 / 8 : ℝ) *
        ∑ k, ((P ^ j) 0 w * (if w = z - unitSite k then 1 else 0) +
              (P ^ j) 0 w * (if w = z + unitSite k then 1 else 0)) := by
    rw [show P w z = _ from walk_transition_apply N w z]
    rw [mul_left_comm, Finset.mul_sum]
    simp only [mul_add]
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem wrapWalkSite_add (N : ℕ) (a b : Site) :
    wrapWalkSite N (a + b) = wrapWalkSite N a + wrapWalkSite N b := by
  funext i
  exact Int.cast_add ..

private theorem wrapWalkSite_sub (N : ℕ) (a b : Site) :
    wrapWalkSite N (a - b) = wrapWalkSite N a - wrapWalkSite N b := by
  funext i
  exact Int.cast_sub ..

/-- Finite-step walk kernels commute with reduction modulo the torus side. -/
public theorem randomWalkKernelTorus : RandomWalkKernel.torus.Stmt := by
  classical
  intro N _ j z
  refine ⟨walk_summable_lifts N j _, ?_⟩
  induction j generalizing z with
  | zero =>
    have hwrap {v : Site} (h : liftSite z + (N : ℤ) • v = 0) : z = 0 := by
      have hh := congrArg (wrapWalkSite N) h
      rw [wrapWalkSite_period, wrapWalkSite_lift] at hh
      rw [show wrapWalkSite N 0 = 0 by funext i; simp [wrapWalkSite]] at hh
      exact hh
    have hz : liftSite z = 0 ↔ z = 0 := by
      constructor
      · intro h
        exact hwrap (by simpa using h : liftSite z + (N : ℤ) • (0 : Site) = 0)
      · rintro rfl
        funext i
        simp [liftSite]
    rw [pow_zero, tsum_eq_single (0 : Site)]
    · simp [randomWalkKernel_zero, Matrix.one_apply, eq_comm (a := (0 : TorusSite N)), hz]
    · intro v hv
      rw [randomWalkKernel_zero, ite_eq_right]
      intro he
      have hz₀ := hwrap he
      subst z
      apply hv
      funext i
      have hi : (N : ℤ) * v i = 0 := by
        simpa [liftSite, Pi.zero_def] using congrFun he i
      exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast NeZero.ne N)
  | succ j ih =>
    rw [walk_pow_succ]
    simp_rw [ih]
    conv_rhs => arg 1; intro v; rw [randomWalkKernel]
    rw [tsum_mul_left, Summable.tsum_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hplus (v : Site) : liftSite z + (N : ℤ) • v + unitVec k =
          liftSite z + unitVec k + (N : ℤ) • v := add_right_comm _ _ _
      have hminus (v : Site) : liftSite z + (N : ℤ) • v - unitVec k =
          liftSite z - unitVec k + (N : ℤ) • v := by abel
      simp_rw [hplus, hminus]
      rw [(walk_summable_lifts N j _).tsum_add (walk_summable_lifts N j _), add_comm]
      congr 1
      · apply walk_tsum_same_class
        rw [wrapWalkSite_lift, wrapWalkSite_add, wrapWalkSite_lift, wrapWalkSite_unit]
      · apply walk_tsum_same_class
        rw [wrapWalkSite_lift, wrapWalkSite_sub, wrapWalkSite_lift, wrapWalkSite_unit]
    · intro k _
      simp_rw [add_right_comm (liftSite z) _ (unitVec k),
        show ∀ v : Site, liftSite z + (N : ℤ) • v - unitVec k =
          liftSite z - unitVec k + (N : ℤ) • v from fun v => by abel]
      exact (walk_summable_lifts N j _).add (walk_summable_lifts N j _)

end Phi44.Proofs
