module

public import SigmaModel.Statements.Drift.Map
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# DriftMapContraction, L2285–L2286 and L2375–L2408

The normalization in the formal matching determines the two scalar increments
and the output jet from a fixed input jet.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapContraction

theorem quadratic_jet (a b c : ℝ) (j : Fin 3) :
    iteratedDeriv j.val (fun t : ℝ => a + t ^ 1 * b + t ^ 2 * c) 0 =
      j.val.factorial * (![a, b, c] j) := by
  have h (n : ℕ) : iteratedDeriv n (fun t : ℝ => a + t ^ 1 * b + t ^ 2 * c) 0 =
      (if n = 0 then a else 0) + iteratedDeriv n (fun t : ℝ => t ^ 1) 0 * b +
        iteratedDeriv n (fun t : ℝ => t ^ 2) 0 * c := by
    have hm (m : ℕ) (x : ℝ) :
        iteratedDeriv n (fun t : ℝ => t ^ m * x) 0 =
          iteratedDeriv n (fun t : ℝ => t ^ m) 0 * x := by
      calc
        _ = iteratedDeriv n (fun t : ℝ => x * t ^ m) 0 := by simp only [mul_comm]
        _ = _ := by rw [iteratedDeriv_const_mul_field, mul_comm]
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const, hm, hm]
  rw [h]
  fin_cases j <;> norm_num [iteratedDeriv_pow, iteratedDeriv_fun_id, Nat.descFactorial]

theorem coupling_jet (a b c α ζ : ℝ) (j : Fin 3) :
    let r := driftCoupling α ζ
    iteratedDeriv j.val (fun t => r t * (a + (t / r t) ^ 1 * b + (t / r t) ^ 2 * c)) 0 =
      j.val.factorial * (![a, b + α * a, c + ζ * a] j) := by
  let r := driftCoupling α ζ
  let P := fun t : ℝ => a + t ^ 1 * (b + α * a) + t ^ 2 * (c + ζ * a)
  let Q := fun t : ℝ => (r t)⁻¹ * c - c
  have hr₀ : r 0 = 1 := by simp [r, driftCoupling]
  have hr : ContDiff ℝ ⊤ r := by unfold r driftCoupling; fun_prop
  have hQ : ContDiffAt ℝ (j.val : WithTop ℕ∞) Q 0 :=
    ((hr.contDiffAt.of_le le_top).inv (hr₀ ▸ one_ne_zero)).mul
      contDiffAt_const |>.sub contDiffAt_const
  have hQ₀ : Q 0 = 0 := by simp [Q, hr₀]
  have he : (fun t => r t * (a + (t / r t) ^ 1 * b + (t / r t) ^ 2 * c)) =ᶠ[𝓝 0]
      (fun t => P t + t ^ 2 * Q t) := by
    filter_upwards [hr.continuous.continuousAt.eventually_ne (hr₀ ▸ one_ne_zero)] with t ht
    have heq : r t = 1 + α * t + ζ * t ^ 2 := rfl
    dsimp only [P, Q]
    rw [inv_eq_one_div]
    field_simp
    rw [heq]
    ring
  change iteratedDeriv j.val
    (fun t => r t * (a + (t / r t) ^ 1 * b + (t / r t) ^ 2 * c)) 0 = _
  have hPow : ContDiffAt ℝ (j.val : WithTop ℕ∞) (fun t : ℝ => t ^ 2) 0 := by fun_prop
  rw [he.iteratedDeriv_eq j.val, iteratedDeriv_fun_add (by dsimp only [P]; fun_prop)
    (hPow.mul hQ), iteratedDeriv_fun_mul hPow hQ]
  have hP := quadratic_jet a (b + α * a) (c + ζ * a) j
  change iteratedDeriv j.val P 0 = _ at hP
  rw [hP]
  suffices hz : (∑ i ∈ Finset.range (j.val + 1),
      (j.val.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => t ^ 2) 0 *
      iteratedDeriv (j.val - i) Q 0) = 0 by rw [hz, add_zero]
  fin_cases j <;>
    norm_num [Finset.sum_range_succ, iteratedDeriv_pow, iteratedDeriv_zero, Nat.descFactorial, hQ₀]

end SigmaModel.DriftMapContraction
