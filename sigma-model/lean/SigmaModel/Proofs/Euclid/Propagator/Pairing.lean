module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiation of finite pairings of linear ODE solutions (P2:L2579)
-/

public section

namespace SigmaModel.LinearODE

open Finset

theorem product_derivative {I : Type*} [Fintype I]
    (a b : ℝ → I → I → ℝ) (u v : ℝ → I → ℝ)
    (hu : ∀ r i, HasDerivAt (fun r => u r i) (∑ k, u r k * a r k i) r)
    (hv : ∀ r i, HasDerivAt (fun r => v r i) (-(∑ k, b r i k * v r k)) r)
    (r : ℝ) : HasDerivAt (fun r => ∑ i, u r i * v r i)
      (∑ i, ∑ k, u r i * (a r i k - b r i k) * v r k) r := by
  convert HasDerivAt.fun_sum (u := (univ : Finset I))
    (fun i _ => (hu r i).mul (hv r i)) using 1
  simp only [sub_mul, mul_sub, mul_neg, sum_sub_distrib, sum_add_distrib,
    sum_neg_distrib, sum_mul, mul_sum]
  have hswap : (∑ i, ∑ k, u r k * a r k i * v r i) =
      ∑ i, ∑ k, u r i * a r i k * v r k := sum_comm
  rw [hswap]
  have h₂ : (∑ i, ∑ k, u r i * (b r i k * v r k)) =
      ∑ i, ∑ k, u r i * b r i k * v r k := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  rw [h₂]
  ring

theorem conserved_pairing {I : Type*} [Fintype I]
    (a : ℝ → I → I → ℝ) (u v : ℝ → I → ℝ)
    (ha : ∀ r i k, a r i k = a r k i)
    (hu : ∀ r i, HasDerivAt (fun r => u r i) (∑ k, a r i k * u r k) r)
    (hv : ∀ r i, HasDerivAt (fun r => v r i) (-(∑ k, a r i k * v r k)) r)
    (s t : ℝ) : (∑ i, u s i * v s i) = ∑ i, u t i * v t i := by
  have hu' (r : ℝ) (i : I) :
      HasDerivAt (fun r => u r i) (∑ k, u r k * a r k i) r := by
    convert hu r i using 1
    apply sum_congr rfl
    intro k _
    rw [ha r k i, mul_comm]
  have hd (r : ℝ) : HasDerivAt (fun r => ∑ i, u r i * v r i) 0 r := by
    simpa using product_derivative a a u v hu' hv r
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) s t

end SigmaModel.LinearODE
