module

public import Phi44.Defs.S8a.StepObjects

/-! The two contractions of the Wick polynomial, paper line 3548. -/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs

variable {N b : ℕ} [NeZero N] [NeZero b]

private theorem sum_comm_three {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → Y → Y → ℝ) :
    (∑ a, ∑ u, ∑ v, ∑ z, F a u v z) = ∑ u, ∑ v, ∑ z, ∑ a, F a u v z := by
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  exact sum_comm

private theorem sum_comm_two {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → Y → ℝ) :
    (∑ a, ∑ u, ∑ v, F a u v) = ∑ u, ∑ v, ∑ a, F a u v := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem diagonal_contract {X : Type*} [Fintype X] (J : Matrix X (TorusSite N) ℝ)
    (C : Matrix (TorusSite N) (TorusSite N) ℝ) (a : X) :
    (J * C * Jᵀ) a a = ∑ u, ∑ v, J a u * J a v * C u v := by
  simp only [Matrix.mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

/-- The first derivative leaves three free profile indices. -/
public theorem tunedEnergy_force_contract (m : ℕ) (ν t : ℝ) (φ : TorusField N) (x : TorusSite N) :
    let J := condMean b 0 m N ν t
    let V := levelZeroCov b m N ν t
    let C := refCov b m N ν t
    (∑ a, J a x * (((J *ᵥ φ) a) ^ 3 - 3 * V a a * (J *ᵥ φ) a)) =
      ∑ u, ∑ v, ∑ z, quarticProfile b m N ν t ![x, u, v, z] *
        (φ u * φ v * φ z - 3 * φ u * C v z) := by
  intro J V C
  have hp (u v z : TorusSite N) :
      quarticProfile b m N ν t ![x, u, v, z] = ∑ a, J a x * J a u * J a v * J a z := by
    unfold quarticProfile
    apply sum_congr rfl
    intro a _
    rw [Fin.prod_univ_four]
    change J a x * J a u * J a v * J a z = _
    rfl
  simp_rw [hp, sum_mul]
  rw [← sum_comm_three]
  apply sum_congr rfl
  intro a _
  let f (u : TorusSite N) := J a u * φ u
  let c (v z : TorusSite N) := J a v * J a z * C v z
  have hf : (J *ᵥ φ) a = ∑ u, f u := rfl
  have hc : V a a = ∑ v, ∑ z, c v z := diagonal_contract J C a
  have he (u v z : TorusSite N) :
      J a x * J a u * J a v * J a z * (φ u * φ v * φ z - 3 * φ u * C v z) =
        J a x * (f u * (f v * f z) - (3 * f u) * c v z) := by
    dsimp only [f, c]
    ring
  simp only [hf, hc, he, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

/-- The second derivative leaves two free profile indices. -/
public theorem tunedEnergy_hessian_contract (m : ℕ) (ν t : ℝ) (φ : TorusField N) (x y : TorusSite N) :
    let J := condMean b 0 m N ν t
    let V := levelZeroCov b m N ν t
    let C := refCov b m N ν t
    (∑ a, J a x * J a y * (((J *ᵥ φ) a) ^ 2 - V a a)) =
      ∑ u, ∑ v, quarticProfile b m N ν t ![x, y, u, v] * (φ u * φ v - C u v) := by
  intro J V C
  have hp (u v : TorusSite N) :
      quarticProfile b m N ν t ![x, y, u, v] = ∑ a, J a x * J a y * J a u * J a v := by
    unfold quarticProfile
    apply sum_congr rfl
    intro a _
    rw [Fin.prod_univ_four]
    change J a x * J a y * J a u * J a v = _
    rfl
  simp_rw [hp, sum_mul]
  rw [← sum_comm_two]
  apply sum_congr rfl
  intro a _
  let f (u : TorusSite N) := J a u * φ u
  let c (u v : TorusSite N) := J a u * J a v * C u v
  have hf : (J *ᵥ φ) a = ∑ u, f u := rfl
  have hc : V a a = ∑ u, ∑ v, c u v := diagonal_contract J C a
  have he (u v : TorusSite N) :
      J a x * J a y * J a u * J a v * (φ u * φ v - C u v) =
        (J a x * J a y) * (f u * f v - c u v) := by
    dsimp only [f, c]
    ring
  simp only [hf, hc, he, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

end Phi44.Proofs
