module

public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed torus bonds and squared partition identities

The two neighbors of a coordinate count separately if they coincide.
The loops of the one-site torus are harmless because localized
Hessian differences vanish on the diagonal.
-/

open Finset
open scoped Matrix ComplexConjugate

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- Number of directed bonds between two sites, with both coordinate directions. -/
@[expose] public def localityBonds (x y : TorusSite L) : ℝ :=
  ∑ k : Fin 4, ((if y = x + unitSite k then 1 else 0) + (if y = x - unitSite k then 1 else 0))

omit [NeZero L] in
public theorem locality_bonds_nonneg (x y : TorusSite L) : 0 ≤ localityBonds x y := by
  apply sum_nonneg
  intro k _
  split_ifs <;> norm_num

omit [NeZero L] in
public theorem locality_bonds_symm (x y : TorusSite L) : localityBonds x y = localityBonds y x := by
  unfold localityBonds
  apply sum_congr rfl
  intro k _
  have hp : (y = x + unitSite k) ↔ (x = y - unitSite k) :=
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have hm : (y = x - unitSite k) ↔ (x = y + unitSite k) :=
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp only [hp, hm, add_comm]

/-- The row sum of the directed bond multiplicities is eight. -/
public theorem locality_bonds_sum (x : TorusSite L) : ∑ y, localityBonds x y = 8 := by
  unfold localityBonds
  rw [sum_comm]
  norm_num [sum_add_distrib]

omit [NeZero L] in
/-- Each directed bond has length at most one. -/
public theorem locality_neighbor_distance (x : TorusSite L) (k : Fin 4) :
    torusDist x (x + unitSite k) ≤ 1 := by
  rw [coercive_dist_comm, torusDist]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by norm_num, ?_⟩
  rw [sum_eq_single k]
  · have hc : cdist ((x + unitSite (N := L) k) k) (x k) ≤ 1 := by
      unfold cdist
      exact (min_le_left ..).trans (by
        have hv : (1 : ZMod L).val ≤ 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast]
          exact Nat.mod_le _ _
        simpa [unitSite] using hv)
    have hr : (cdist ((x + unitSite (N := L) k) k) (x k) : ℝ) ≤ 1 := by exact_mod_cast hc
    exact pow_le_pow_left₀ (by positivity) hr 2
  · intro j _ hj
    simp [unitSite, Pi.single_eq_of_ne hj, cdist]
  · simp

omit [NeZero L] in
public theorem locality_bonds_distance {x y : TorusSite L} (h : localityBonds x y ≠ 0) :
    torusDist x y ≤ 1 := by
  by_contra! hdist
  apply h
  unfold localityBonds
  refine sum_eq_zero fun k _ => ?_
  have h₁ : y ≠ x + unitSite k := fun he => hdist.not_ge (he ▸ locality_neighbor_distance x k)
  have h₂ : y ≠ x - unitSite k := by
    intro he
    have hh : y + unitSite k = x := by rw [he, sub_add_cancel]
    have hn := locality_neighbor_distance y k
    rw [hh, coercive_dist_comm] at hn
    exact hdist.not_ge hn
  simp only [h₁, h₂, ite_false, add_zero]

omit [NeZero L] in
public theorem locality_hessian_bonds (mass g : ℝ) (φ : TorusField L) (x y : TorusSite L)
    (h : x ≠ y) : gibbsHessian L mass g φ x y = -localityBonds x y := by
  simp [gibbsHessian, laplacian, localityBonds, h, Ne.symm h]

/-- A symmetric nonnegative weight bounded by a constant on the bonds
can be summed against real parts of complex products by Young's inequality. -/
public theorem locality_bonds_pair_le (w : TorusSite L → TorusSite L → ℝ)
    (f : TorusSite L → ℂ) {K : ℝ} (hw₀ : ∀ x y, 0 ≤ w x y)
    (hw : ∀ x y, localityBonds x y ≠ 0 → w x y ≤ K) :
    (∑ x, ∑ y, localityBonds x y * w x y * (conj (f x) * f y).re) ≤
      8 * K * ∑ x, ‖f x‖ ^ 2 := by
  have hterm (x y : TorusSite L) :
      localityBonds x y * w x y * (conj (f x) * f y).re ≤
        localityBonds x y * (K * ((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2)) := by
    by_cases hz : localityBonds x y = 0
    · simp [hz]
    · have hp := Complex.re_le_norm (conj (f x) * f y)
      rw [norm_mul, Complex.norm_conj] at hp
      have hy : ‖f x‖ * ‖f y‖ ≤ (‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2 := by
        nlinarith only [sq_nonneg (‖f x‖ - ‖f y‖)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hp.trans hy) (hw₀ x y)).trans
          (mul_le_mul_of_nonneg_right (hw x y hz) (by positivity)))
        (locality_bonds_nonneg ..)
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hterm x y).trans_eq ?_
  have h₁ : (∑ x, ∑ y, localityBonds x y * ‖f x‖ ^ 2) = 8 * ∑ x, ‖f x‖ ^ 2 := by
    simp_rw [← sum_mul, locality_bonds_sum, mul_sum]
  have h₂ : (∑ x, ∑ y, localityBonds x y * ‖f y‖ ^ 2) = 8 * ∑ x, ‖f x‖ ^ 2 := by
    rw [sum_comm]
    simp_rw [fun x y => locality_bonds_symm y x]
    exact h₁
  have hn (x y : TorusSite L) :
      localityBonds x y * (K * ((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2)) =
        (K / 2) * (localityBonds x y * ‖f x‖ ^ 2 + localityBonds x y * ‖f y‖ ^ 2) := by ring
  simp_rw [hn, ← mul_sum, sum_add_distrib, h₁, h₂]
  ring

/-- The algebraic identity for a squared partition, used in (e.offbond)
and in (e.decay) at line 4195. -/
public theorem locality_partition_product {I : Type*} (S : Finset I)
    (p q : I → ℝ) :
    (∑ i ∈ S, p i * q i) =
      ((∑ i ∈ S, p i ^ 2) + (∑ i ∈ S, q i ^ 2)) / 2 -
        (∑ i ∈ S, (p i - q i) ^ 2) / 2 := by
  have h (i : I) : (p i - q i) ^ 2 = p i ^ 2 + q i ^ 2 - 2 * (p i * q i) := by ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

end Phi44.Proofs
