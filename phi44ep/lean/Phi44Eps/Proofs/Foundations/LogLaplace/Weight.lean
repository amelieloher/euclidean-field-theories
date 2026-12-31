module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Exponential weights

Bounds of `exp(∑_j θ_j Y_j)` and of products of the `Y_j` by functions of `∑_j |Y_j|`, and the integrability of `exp(a ∑_j |Y_j|)`. Ported from phi44, `Proofs/Foundations/Fnd/Cumul/Laplace.lean`.
-/

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LogLaplace

section Weight

variable {Ω J : Type*} [Fintype J] (Y : J → Ω → ℝ)

/-- `∑_j |Y_j|`. -/
@[expose] public def totalAbs (x : Ω) : ℝ := ∑ j, |Y j x|

/-- The linear functional `θ ↦ ∑_j θ_j Y_j`. -/
@[expose] public noncomputable def observable (x : Ω) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ j, Y j x • ContinuousLinearMap.proj j

/-- The value of the linear functional. -/
public theorem observable_apply (x : Ω) (θ : J → ℝ) : observable Y x θ = ∑ j, θ j * Y j x := by
  simp only [observable, _root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

/-- The sum of the absolute values is nonnegative. -/
public theorem totalAbs_nonneg (x : Ω) : 0 ≤ totalAbs Y x := sum_nonneg fun _ _ => abs_nonneg _

/-- Each variable is bounded by the sum of the absolute values. -/
public theorem abs_le_totalAbs (x : Ω) (j : J) : |Y j x| ≤ totalAbs Y x :=
  single_le_sum (f := fun i => |Y i x|) (fun _ _ => abs_nonneg _) (mem_univ j)

/-- The norm of the linear functional. -/
public theorem norm_observable_le (x : Ω) : ‖observable Y x‖ ≤ totalAbs Y x := by
  apply ContinuousLinearMap.opNorm_le_bound _ (totalAbs_nonneg Y x)
  intro θ
  rw [observable_apply, Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |θ j * Y j x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖θ‖ * |Y j x| := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm θ j) (abs_nonneg _)
    _ = _ := by rw [← mul_sum, mul_comm]; rfl

/-- The bound of the exponential weight. -/
public theorem weight_bound (θ : J → ℝ) (x : Ω) :
    Real.exp (∑ j, θ j * Y j x) ≤ Real.exp (‖θ‖ * totalAbs Y x) := by
  rw [← observable_apply]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ‖observable Y x θ‖ := le_abs_self _
    _ ≤ ‖observable Y x‖ * ‖θ‖ := (observable Y x).le_opNorm θ
    _ ≤ totalAbs Y x * ‖θ‖ := mul_le_mul_of_nonneg_right (norm_observable_le Y x) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- An exponential absorbs a power. -/
public theorem exp_times_pow_bound (u : ℝ) (hu : 0 ≤ u) (n : ℕ) (b : ℝ) :
    Real.exp (b * u) * u ^ n ≤ (n.factorial : ℝ) * Real.exp ((b + 1) * u) := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp u hu n)
  rw [add_mul, one_mul, Real.exp_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by rwa [mul_comm] at h) (Real.exp_pos _).le

/-- A product of some of the variables is bounded by a power of the sum of their absolute values. -/
public theorem norm_prod_bound {ι : Type*} (B : Finset ι) (j : ι → J) (x : Ω) :
    ‖∏ i ∈ B, Y (j i) x‖ ≤ totalAbs Y x ^ #B := by
  rw [norm_prod, ← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => abs_le_totalAbs Y x (j i))

/-- If all the functions `exp(∑_j θ_j Y_j)` are integrable, then so are the functions `exp(a ∑_j |Y_j|)`. -/
public theorem integrable_exp_totalAbs [MeasurableSpace Ω] {μ : Measure Ω} (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ θ : J → ℝ, Integrable (fun x => Real.exp (∑ j, θ j * Y j x)) μ) (a : ℝ) :
    Integrable (fun x => Real.exp (a * totalAbs Y x)) μ := by
  classical
  have hi : Integrable (fun x => ∑ T ∈ (univ : Finset J).powerset,
      Real.exp (∑ j, (if j ∈ T then |a| else -|a|) * Y j x)) μ :=
    integrable_finsetSum _ fun T _ => hexp fun j => if j ∈ T then |a| else -|a|
  refine hi.mono' (by unfold totalAbs; fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (∑ j, |a * Y j x|) := by
      apply Real.exp_le_exp.mpr
      simp_rw [abs_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right (le_abs_self a) (totalAbs_nonneg Y x)
    _ = ∏ j, Real.exp |a| ^ |Y j x| := by
      rw [Real.exp_sum]
      exact prod_congr rfl fun j _ => by rw [abs_mul, Real.exp_mul]
    _ ≤ ∏ j, (Real.exp (|a| * Y j x) + Real.exp (-|a| * Y j x)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
      rw [← Real.exp_mul]
      rcases abs_cases (Y j x) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [h, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ = _ := by
      rw [prod_add]
      refine sum_congr rfl fun T _ => ?_
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      rw [← sum_sdiff (subset_univ T), add_comm]
      congr 1
      · exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_sdiff.mp hj).2]
      · exact sum_congr rfl fun j hj => by rw [ite_eq_left hj]

end Weight

end Phi44Eps.Proofs.LogLaplace
