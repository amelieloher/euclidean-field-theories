module

public import SigmaModel.Proofs.Drift.MapRegularity.KernelBounds
import SigmaModel.Proofs.Drift.MapRegularity.Inverse
import Mathlib.Analysis.Matrix.Normed

/-!
# Time derivatives of a quadratic precision inverse

L2317–L2325 and L2430. Differentiate the inverse identity and bound
each insertion by the weighted row and column norms.
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Operator Topology

namespace SigmaModel.DriftMapFold

theorem time_inverse_smooth {X : Type} [Fintype X] [DecidableEq X]
    (H : ℝ → Matrix X X ℝ) (u : ℝ) (n : ℕ)
    (hH : ContDiffAt ℝ n H u) (hUnit : IsUnit (H u)) :
    ContDiffAt ℝ n (fun t => (H t)⁻¹) u := by
  obtain ⟨v, hv⟩ := hUnit
  have h := hv ▸ contDiffAt_ringInverse (n := (n : WithTop ℕ∞)) ℝ v
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact h.comp u hH

theorem time_inverse_recurrence {X : Type} [Fintype X] [DecidableEq X]
    (H : ℝ → Matrix X X ℝ) (u : ℝ) (j : ℕ)
    (hH : ContDiffAt ℝ (j + 1 : ℕ) H u)
    (hUnit : ∀ᶠ t in 𝓝 u, IsUnit (H t)) :
    let C (t : ℝ) := (H t)⁻¹
    iteratedDeriv (j + 1) C u = -C u *
      ∑ k ∈ Finset.range (j + 1), (j + 1).choose (k + 1) *
        iteratedDeriv (k + 1) H u * iteratedDeriv (j - k) C u := by
  intro C
  have hUnit₀ := hUnit.self_of_nhds
  have hC := time_inverse_smooth H u (j + 1) hH hUnit₀
  have h : (fun t => H t * C t) =ᶠ[𝓝 u] (fun _ => (1 : Matrix X X ℝ)) := by
    filter_upwards [hUnit] with t ht
    change H t * (H t)⁻¹ = 1
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.mul_inverse_cancel _ ht
  have hd := h.iteratedDeriv_eq (j + 1)
  rw [iteratedDeriv_fun_mul hH hC, iteratedDeriv_const, ite_eq_right (by omega : j + 1 ≠ 0)] at hd
  rw [Finset.sum_range_succ'] at hd
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.add_sub_add_right] at hd
  have he : H u * iteratedDeriv (j + 1) C u =
      -(∑ k ∈ Finset.range (j + 1), (j + 1).choose (k + 1) *
        iteratedDeriv (k + 1) H u * iteratedDeriv (j - k) C u) := by
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hd)
  have hInv : C u * H u = 1 := by
    change (H u)⁻¹ * H u = 1
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.inverse_mul_cancel _ hUnit₀
  calc
    _ = C u * (H u * iteratedDeriv (j + 1) C u) := by rw [← Matrix.mul_assoc, hInv, one_mul]
    _ = _ := by rw [he, mul_neg, neg_mul]

end SigmaModel.DriftMapFold
